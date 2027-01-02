# Core and source witness audits

The S1 receipt readers also use `kernel_cases integer FILE` to check the
exact decimal spelling of a lifted coefficient. `kernel_cases array FILE`
formats a JSON array of Lean terms. The matrix command separately checks
the shape, signed bounds and weights when reconstructing a host call.

Use the pinned Lean toolchain in `formal/lean` and build the audit modules
first. From the repository root run

```sh
bash formal/lean/audit/NativeProof/core_witness.sh
bash formal/lean/audit/NativeProof/source_witness.sh --kamotsu "$PWD/target/makoto/bin/kamotsu"
```

The Core audit uses the reviewed digest in
[`np_audited.mkt`](../../../../../toolchain/nativeproof/np_audited.mkt). Pass
`--candidate-core` only while qualifying a replacement. This permits a
different digest and skips the in-memory check, which needs a pinned kernel.
Repeat `--matrix FILE` for extra JSON objects with `rows` and `weights`.
Both audits build [`kernel_runner.mkt`](../production/kernel_runner.mkt), which
runs the checker in the production interpreter. They need a compiler built
from the current sources in `MAKOTO_SEED`. `--runner PATH` names a finished
program with the same interface, and `--lean-path PATH` already compiled
audit modules.

* `kernel_model` checks the digest, discovers the four actual function
  indices and produces typed and erased Lean declarations.
* `kernel_cases` prepares the input vectors and the independent limb model.
  The interpreter receives only the requests. Lean checks its returned
  values, mutations and step counts against both semantics. The runner
  must also refuse reduced step and depth bounds.
* `core_decoder` builds a Lean proof from canonical Core bytes. The pinned
  run then uses `core_memory.sh` and `live_kernel` to check the functions
  borrowed directly from the interpreter.
* `source_case` checks the released obligation, its content-addressed
  evidence and the regenerated proposition before emitting the three source
  theorems. Both coefficient choices must reject the strict inequality.

To check the renderers with recorded inputs, set `KAMOTSU` to a compiler
from this checkout and run `bash kernel_cases/test.sh`,
`bash core_decoder/test.sh` and `bash live_kernel/test.sh` from this audit
directory. The fixtures exercise generation and error handling. Use the
full commands above for fresh observations and independent proof checking.
