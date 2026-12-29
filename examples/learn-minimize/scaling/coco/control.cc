// Exercise the real callback with a deterministic callable. The five
// observations are then scored by the production Makoto reader.
#include "trial.hpp"
#include <algorithm>

static size_t calls = 0;

static PyObject *objective(PyObject *, PyObject *point) {
    double expected[] = {(scale / 2) * (10. / grid_max) - 5., -5., -5., 5., 5.};
    double costs[] = {0., -50., -50., -90., -99.};
    try {
        Object x = PySequence_GetItem(point, 0);
        require(calls < 5 && x.number() == expected[calls], "wrong grid coordinate");
        return PyFloat_FromDouble(costs[calls++]);
    } catch (const std::exception &e) {
        PyErr_SetString(PyExc_ValueError, e.what());
        return nullptr;
    }
}

static void controls() {
    Bindings api;
    for (double x : {0., .5 / scale, 1.5 / scale, std::nextafter(16., 0.), 16.,
                     std::nextafter(16., 17.), 1024., 0x1p100}) {
        for (double y : {x, -x}) {
            double rounded = std::nearbyint(y * scale) / scale;
            for (bool retraced : {false, true})
                require(api.score(y, retraced) == rounded, "Q48 rounding mismatch");
        }
    }
    static PyMethodDef method = {"objective", objective, METH_O, nullptr};
    Object fn = PyCFunction_New(&method, nullptr);
    Object problem = module("functools").attr("partial").invoke("O", fn.p);
    Object best = PyFloat_FromDouble(-100.);
    require(PyObject_SetAttrString(problem.p, "_best_value", best.p) == 0, "fixture optimum");

    Object low = Py_BuildValue("[d]", -5.), high = Py_BuildValue("[d]", 5.);
    Object zero = Py_BuildValue("[d]", 0.);
    uint64_t start = 0, end = grid_max;
    Trial trial(api, problem, 1, 5, false, false);
    bool rejected = false;
    try { trial.proposal(low.p); } catch (const std::runtime_error &) { rejected = true; }
    require(rejected && !calls, "wrong first point accepted");
    trial.proposal(zero.p);
    trial.proposal(low.p);
    trial.indices(&start);
    trial.proposal(high.p);
    trial.indices(&end);
    try { trial.proposal(zero.p); } catch (const std::runtime_error &) {}
    require(calls == 5 && PyErr_ExceptionMatches(api.reached.p), "budget exceeded");
    PyErr_Clear();
    trial.write(stdout, 0, calls, trial.elapsed(), false);
}

int main() {
    start_bindings();
    try {
        controls();
    } catch (const std::exception &e) {
        if (PyErr_Occurred()) PyErr_Print();
        std::fprintf(stderr, "%s\n", e.what());
        return 1;
    }
    return Py_FinalizeEx() < 0;
}
