# Instrument the Sail register heap

Use Kamotsu built from this checkout. The portable test exercises
individual C expressions, checks borrowed stack headers and rejects
changed model and runtime inputs.

```sh
d=formal/native/reconciliation
sh "$d/heap_sources/test.sh"
```

To repeat the full source checks, point `MAKOTO_HEAP_MODEL` at the
uncompressed Arm snapshot and `MAKOTO_SAIL_RUNTIME` at the directory
containing the Sail 0.17.1 `sail.c` and `rts.c`.

The [rewriter](src/main.mkt) takes a mode and a source path. It writes
the complete C translation unit or header to standard output only after
its checks pass. The observer supplies the following inputs.

| Mode | Input and checks |
| --- | --- |
| `model` | The pinned `armv9.c`, all 516 guarded accesses and the output digest |
| `header` | The same model and the digest of the generated register declarations and traversal code |
| `arithmetic` | The arithmetic runtime, 160 long bit accesses and the output digest |
| `system` | The step observer's runtime, two borrowed stack lifetimes when present and eight long bit accesses |

The `vector` and `runtime` modes exercise individual rewrites without
the production counts or digests. The [header generator](src/registers.mkt)
derives the 1,391 static roots, nested fields and 111 traversal calls
from C declarations. Compile-time assertions check the assumed Darwin
LP64 representation. The independent symbol and object checks still
derive their own layout from the original model.

These checks cover one pinned translation unit. The [storage
audit](../grouped-arm64.md#indirect-register-storage) describes the C
and GMP assumptions, live probe and independent snapshot checks.
