# Runtime paths around the batch

This library follows the machine code of the Rust runtime that the measured batch depends on. It replaces the analysis in `isa_runtime.py`. Registers and private stack bytes are terms, as in [`access_analysis`](../access_analysis), and the entry stack pointer is any multiple of 16.

- `runtime_paths` has the entry values, one execution step in a bounded frame, the thunk of ten instructions that calls the closure, and the 91 instructions from an assertion to the shared panic counter.
- `runtime_replay` executes the same 91 instructions along the schedule of [`handler_checks`](../handler_checks) and compares every address, stored value, loaded value, branch and stack depth with it.
- `runtime_counter` follows both paths after the counter for every old count and every resolver address, along the plan of [`relocation`](../relocation).

The program [`runtime_observer`](../runtime_observer) prints these observations and answers two suites of [`isa_checks`](../isa_checks). Its test uses the modeled image of `relocation`, which has the original words at all sites outside the batch. The Python analysis supplied the expected answers for the paths, nine edited replays and 42 edited instructions.

```sh
sh formal/native/reconciliation/runtime_observer/test.sh "$Z3" [EXECUTABLE]
```

A word that the decoder does not know is refused as an incomplete disassembly. Capstone decodes some of them, and the Python effects then refused an operand or register.
