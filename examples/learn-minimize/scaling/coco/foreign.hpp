// Adapter calls for the pinned external optimizers. Keep their own RNGs,
// ask/tell boundaries, population sizes and stopping exceptions.
#pragma once
#include "trial.hpp"

inline Object evaluate_batch(Trial &trial, PyObject *points) {
    Object rows = PySequence_Fast(points, "expected a sequence of points");
    Py_ssize_t n = PySequence_Fast_GET_SIZE(rows.p);
    Object scores = PyList_New(n);
    for (Py_ssize_t i = 0; i < n; ++i) {
        double value = trial.proposal(PySequence_Fast_GET_ITEM(rows.p, i));
        auto score = PyFloat_FromDouble(value);
        require(score, "score allocation");
        PyList_SET_ITEM(scores.p, i, score);
    }
    return scores;
}

template<bool batch>
PyObject *objective(PyObject *, PyObject *args) {
    try {
        // Subplex also passes a gradient array, which is unused.
        require(PyTuple_GET_SIZE(args) >= 1, "missing proposal");
        auto point = PyTuple_GET_ITEM(args, 0);
        if (batch) return Py_NewRef(evaluate_batch(*active, point).p);
        return PyFloat_FromDouble(active->proposal(point));
    } catch (const std::exception &e) {
        if (!PyErr_Occurred()) PyErr_SetString(PyExc_ValueError, e.what());
        return nullptr;
    }
}

inline void accept_only(PyObject *error) {
    if (!PyErr_ExceptionMatches(error)) throw;
    PyErr_Clear();
}

struct Solvers {
    Object amm = module("amm_optimizer"), cma = module("cma");
    Object minion = module("minionpy"), nlopt = module("nlopt");

    void run(Trial &t, unsigned index, Word seed) {
        static PyMethodDef one = {"objective", objective<false>, METH_VARARGS, nullptr};
        static PyMethodDef batch = {"batch", objective<true>, METH_VARARGS, nullptr};
        Object evaluate = PyCFunction_New(index == 2 ? &batch : &one, nullptr);
        Py_ssize_t d = t.d, budget = t.budget;
        Object &np = t.api.numpy;
        Object zero = np.attr("zeros").invoke("n", d);
        if (index == 1) {
            amm.attr("minimize").named(PyTuple_Pack(1, evaluate.p),
                Py_BuildValue("{s:O,s:(dd),s:n,s:K}", "x0", zero.p, "bounds", -5., 5.,
                              "budget", budget, "seed", seed));
        } else if (index == 2) {
            Object bound = Py_BuildValue("[(dd)]", -5., 5.);
            Object bounds = PySequence_Repeat(bound.p, d);
            Object opt = minion.attr("LSRTDE").named(PyTuple_Pack(2, evaluate.p, bounds.p),
                Py_BuildValue("{s:[O],s:n,s:K,s:{s:i}}", "x0", zero.attr("tolist").invoke("").p,
                              "maxevals", budget, "seed", seed, "options", "population_size", 32));
            try {
                opt.attr("optimize").invoke("");
            } catch (...) {
                // Retain the charged prefix of the final partial generation.
                accept_only(t.api.reached.p);
            }
        } else if (index == 3) {
            t.proposal(zero.p);
            Object options = Py_BuildValue("{s:O,s:[dd],s:K,s:i}", "CMA_diagonal", Py_True,
                                           "bounds", -5., 5., "seed", seed, "verbose", -9);
            Object es = cma.attr("CMAEvolutionStrategy").invoke("OdO", zero.p, 2., options.p);
            while (!t.full()) {
                Object batch = es.attr("ask").invoke("");
                Object points = PySequence_GetSlice(batch.p, 0, budget - t.observations.size());
                require(PySequence_Length(points.p) > 0, "empty CMA generation");
                Object scores = evaluate_batch(t, points.p);
                if (!t.full()) es.attr("tell").invoke("OO", points.p, scores.p);
            }
        } else if (index == 4) {
            Object opt = nlopt.attr("opt").invoke("On", nlopt.attr("LN_SBPLX").p, d);
            opt.attr("set_lower_bounds").invoke("d", -5.);
            opt.attr("set_upper_bounds").invoke("d", 5.);
            opt.attr("set_initial_step").invoke("d", 2.);
            opt.attr("set_maxeval").invoke("n", budget);
            opt.attr("set_min_objective").invoke("O", evaluate.p);
            Object stalled = nlopt.attr("RoundoffLimited");
            try {
                opt.attr("optimize").invoke("O", zero.p);
            } catch (...) {
                accept_only(stalled.p);
            }
        } else if (index == 5) {
            t.proposal(zero.p);
            Object rng = np.attr("random").attr("default_rng").invoke("K", seed);
            Object integers = rng.attr("integers");
            Object args = Py_BuildValue("(K)", scale);
            Object kwargs = Py_BuildValue("{s:n,s:O}", "size", d, "dtype", np.attr("uint64").p);
            while (!t.full()) {
                Object q = integers.named(args, kwargs);
                Object view = PyMemoryView_FromObject(q.p);
                auto buffer = PyMemoryView_GET_BUFFER(view.p);
                require(PyBuffer_IsContiguous(buffer, 'C') && buffer->len == 8 * d, "random grid");
                t.indices(static_cast<uint64_t *>(buffer->buf));
            }
        } else {
            throw std::runtime_error("unknown external solver");
        }
    }
};
