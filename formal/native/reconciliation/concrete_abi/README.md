# Concrete operand ABI

Run the fixture from the repository root with `KAMOTSU` pointing to a
compiler built from the same checkout. Pass an absolute path to an
already built `concrete_abi` executable as the sole argument to reuse it.

```sh
sh formal/native/reconciliation/concrete_abi/test.sh
```

The [case builder](src/main.mkt) writes the two input banks in target
order, with two copies of each request. The [execution host](../concrete_replay.py)
binds each target to its authenticated formal signature. The supplement
and closure hosts reuse the same request layout. The [width reader](src/widths.mkt)
follows the declared types in the C preamble and the field references in
each helper before the [trace host](../concrete_trace.py) emits the observer.

The fixture pins bytes from the independent producer and checks malformed
declarations and requests. The [full replay](../concrete.md) also needs the
signed parent archives, model, object and runtime.
