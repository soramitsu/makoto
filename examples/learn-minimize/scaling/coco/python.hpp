// Small owning handles for the public CPython ABI. All calls are synchronous
// on a single worker thread. No Python source is compiled or interpreted here.
#pragma once
#define PY_SSIZE_T_CLEAN
#include <Python.h>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

inline void require(bool ok, const char *why) {
    if (!ok) throw std::runtime_error(why);
}

struct Object {
    PyObject *p = nullptr;
    Object() = default;
    Object(PyObject *owned) : p(owned) { require(p, "binding call failed"); }
    Object(const Object &o) : p(Py_XNewRef(o.p)) {}
    Object(Object &&o) : p(std::exchange(o.p, nullptr)) {}
    Object &operator=(Object o) { std::swap(p, o.p); return *this; }
    ~Object() { Py_XDECREF(p); }
    Object attr(const char *name) const { return PyObject_GetAttrString(p, name); }
    template<typename... Args>
    Object invoke(const char *fmt, Args... args) const {
        return PyObject_CallFunction(p, fmt, args...);
    }
    Object named(Object args, Object kwargs) const {
        return PyObject_Call(p, args.p, kwargs.p);
    }
    double number() const {
        double value = PyFloat_AsDouble(p);
        require(!PyErr_Occurred(), "expected floating point result");
        return value;
    }
    uint64_t integer() const {
        uint64_t value = PyLong_AsUnsignedLongLong(p);
        require(!PyErr_Occurred(), "expected unsigned integer");
        return value;
    }
};

inline Object module(const char *name) {
    return PyImport_ImportModule(name);
}

inline void start_bindings() {
    for (auto key : {"OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
                     "VECLIB_MAXIMUM_THREADS"})
        setenv(key, "1", 1);
    PyConfig config;
    PyConfig_InitPythonConfig(&config);
    config.write_bytecode = 0;
    config.parse_argv = 0;
    PyStatus status = PyConfig_SetBytesString(&config, &config.program_name, COCO_PYTHON);
    if (!PyStatus_Exception(status)) status = Py_InitializeFromConfig(&config);
    PyConfig_Clear(&config);
    if (PyStatus_Exception(status)) Py_ExitStatusException(status);
}
