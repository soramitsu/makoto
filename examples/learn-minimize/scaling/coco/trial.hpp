// Foreign callback boundary. A packet contains five little-endian 64-bit
// words (solver, calls, COCO charge, ns, fopt) then (value, ns) per call.
// The optional diagnostic trace appends a row-major array of Q48 indices.
#pragma once
#include "python.hpp"
#include <chrono>
#include <cmath>
#include <limits>

using Clock = std::chrono::steady_clock;
using Word = unsigned long long;
constexpr Word scale = 1ULL << 48;
constexpr Word grid_max = scale - 1;

inline Word grid(double x) {
    require(std::isfinite(x), "nonfinite proposal");
    x = x < -5 ? -5 : x > 5 ? 5 : x;
    return static_cast<Word>(std::nearbyint((x + 5.) * (grid_max / 10.)));
}
inline double box(Word q) {
    require(q <= grid_max, "proposal outside Q48");
    return q * (10. / grid_max) - 5.;
}

struct Bindings {
    Object coco = module("cocoex"), numpy = module("numpy"), ctypes = module("ctypes");
    Object round = module("builtins").attr("round"), divisor = PyLong_FromUnsignedLongLong(scale);
    Object reached = PyErr_NewException("coco.BudgetReached", nullptr, nullptr);

    double score(double x, bool retraced) const {
        if (!retraced && std::abs(x) >= 16 && std::abs(x) < 0x1p976) return x;
        Object q = round.invoke("d", x * scale);
        return Object(PyNumber_TrueDivide(q.p, divisor.p)).number();
    }
};

// The memory view borrows the solver buffer only during a call.
// ctypes retains the original PyDLL/CDLL GIL convention including retraces.
struct Trial {
    Bindings &api;
    Object problem, view;
    size_t d, budget;
    bool retraced, tracing, failed = false;
    const double *address = nullptr;
    std::vector<double> row;
    struct Observation { double value; Word elapsed; };
    std::vector<Observation> observations;
    std::vector<uint64_t> points;
    Clock::time_point start;

    Trial(Bindings &api, Object problem, size_t d, size_t budget, bool retraced, bool trace)
        : api(api), problem(problem), d(d), budget(budget), retraced(retraced),
          tracing(trace), row(d), start(Clock::now()) {}

    Word elapsed() const {
        return std::chrono::duration_cast<std::chrono::nanoseconds>(Clock::now() - start).count();
    }
    bool full() const { return observations.size() >= budget; }
    double record(const double *x) {
        require(x, "missing proposal");
        if (full()) {
            PyErr_SetNone(api.reached.p);
            throw std::runtime_error("evaluation budget exhausted");
        }
        if (observations.empty())
            for (size_t i = 0; i < d; ++i)
                require(x[i] == box(scale / 2), "first call must be the upper midpoint");
        if (tracing)
            for (size_t i = 0; i < d; ++i) points.push_back(grid(x[i]));
        if (x != address) {
            Object bytes = PyMemoryView_FromMemory(
                reinterpret_cast<char *>(const_cast<double *>(x)), d * sizeof(double), PyBUF_READ);
            view = api.numpy.attr("frombuffer").invoke("OO", bytes.p, api.numpy.attr("float64").p);
            address = x;
        }
        double value = Object(PyObject_CallOneArg(problem.p, view.p)).number();
        double rounded = api.score(value, retraced);
        observations.push_back({value, elapsed()});
        return rounded;
    }
    double indices(const uint64_t *q) {
        require(q, "missing grid proposal");
        for (size_t i = 0; i < d; ++i) row[i] = box(q[i]);
        return record(row.data());
    }
    double proposal(PyObject *point) {
        Object sequence = PySequence_Fast(point, "expected a coordinate sequence");
        require(size_t(PySequence_Fast_GET_SIZE(sequence.p)) == d, "wrong point dimension");
        for (size_t i = 0; i < d; ++i) {
            double x = PyFloat_AsDouble(PySequence_Fast_GET_ITEM(sequence.p, i));
            require(!PyErr_Occurred(), "invalid coordinate");
            row[i] = box(grid(x));
        }
        return record(row.data());
    }
    void write(FILE *out, Word solver, Word charged, Word duration, bool values_only) {
        static_assert(sizeof(Observation) == 16 && sizeof(Word) == 8 && sizeof(double) == 8);
        require(!failed && !observations.empty() && observations.size() == charged,
                "COCO and recorder disagree");
        if (values_only) {
            for (auto sample : observations) std::fwrite(&sample.value, 8, 1, out);
        } else {
            Word header[] = {solver, observations.size(), charged, duration};
            double optimum = problem.attr("_best_value").number();
            std::fwrite(header, 8, 4, out);
            std::fwrite(&optimum, 8, 1, out);
            std::fwrite(observations.data(), 16, observations.size(), out);
            std::fwrite(points.data(), 8, points.size(), out);
        }
        require(!std::ferror(out), "cannot write trial");
    }
};

// One synchronous search per process. Exceptions must not escape ctypes
// callbacks, which would otherwise log and discard the original failure.
static Trial *active = nullptr;
template<bool legacy>
PyObject *solver_objective(PyObject *, PyObject *pointer) {
    try {
        void *data = PyLong_AsVoidPtr(pointer);
        require(data && !PyErr_Occurred(), "invalid proposal address");
        double value = legacy ? active->indices(static_cast<uint64_t *>(data))
                              : active->record(static_cast<double *>(data));
        return PyFloat_FromDouble(value);
    } catch (const std::exception &e) {
        active->failed = true;
        if (PyErr_Occurred()) PyErr_Print();
        std::fprintf(stderr, "COCO callback failed: %s\n", e.what());
        return PyFloat_FromDouble(std::numeric_limits<double>::quiet_NaN());
    }
}

struct Library {
    Object entry, callback_type;
    bool legacy, retraced, target;
    Library(Bindings &api, const char *path, bool previous = false, bool stop = false)
        : retraced(previous), target(stop) {
        Object &ct = api.ctypes;
        Object lib = ct.attr(retraced ? "CDLL" : "PyDLL").invoke("s", path);
        legacy = !target && !PyObject_HasAttrString(lib.p, "search_box");
        entry = lib.attr(target ? "stop_at" : legacy ? "search" : "search_box");
        callback_type = ct.attr("CFUNCTYPE").invoke("OO", ct.attr("c_double").p,
                                                   ct.attr("c_void_p").p);
        Object size = ct.attr("c_size_t");
        Object args = target
            ? Py_BuildValue("(OOOO)", size.p, size.p, ct.attr("c_uint64").p, callback_type.p)
            : Py_BuildValue("(OOO)", size.p, size.p, callback_type.p);
        require(PyObject_SetAttrString(entry.p, "argtypes", args.p) == 0 &&
                PyObject_SetAttrString(entry.p, "restype",
                                       ct.attr(target ? "c_ssize_t" : "c_size_t").p) == 0,
                "bridge signature");
    }
    int64_t search(Trial &trial, Word ceiling) {
        static PyMethodDef box_method = {"box", solver_objective<false>, METH_O, nullptr};
        static PyMethodDef grid_method = {"grid", solver_objective<true>, METH_O, nullptr};
        Object method = PyCFunction_New(legacy ? &grid_method : &box_method, nullptr);
        Object callback = callback_type.invoke("O", method.p);
        Object calls = target
            ? entry.invoke("nnKO", Py_ssize_t(trial.d), Py_ssize_t(trial.budget), ceiling, callback.p)
            : entry.invoke("nnO", Py_ssize_t(trial.d), Py_ssize_t(trial.budget), callback.p);
        auto n = PyLong_AsLongLong(calls.p);
        require(!PyErr_Occurred() && !trial.failed, "solver objective failed");
        require(target || n == int64_t(trial.budget), "unexpected solver search result");
        return n;
    }
};
