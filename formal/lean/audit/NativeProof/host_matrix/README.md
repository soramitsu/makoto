# Signed host matrix audit

Run from the repository root with matching Kamotsu and Rust compilers.

```sh
bash formal/lean/audit/NativeProof/host_matrix.sh
```

The driver builds a temporary package. Set `KAMOTSU` to select the compiler
or `HOST_MATRIX` for a prebuilt observer. Add `--write` only to regenerate
[the definitions](../HostMatrixSource.lean), then recheck
[the host matrix proof](../HostMatrix.lean).

[The source reader](src/lift.mkt) checks the complete word construction,
dimension checks, coefficient traversal, invocation and verdict dispatch.
The tested weight predicate, ordered sign and magnitude fields and cell
limit come from the checked Rust source. Each [change](changes.json) must
be rejected or alter the Lean model. The reader also splices the actual
word and check functions and all six changed versions into the
[Rust observer](../host_matrix.rs).

A separate [Makoto implementation](src/cases.mkt) predicts rejection,
allocation refusal or the ordered column count, selected weights and cell
words. It computes each sign and both 64-bit limbs independently of the
Rust projection. Even a zero-weight row counts toward the 65,536-cell cap.
All eight cases run on all seven Rust versions. Every mutation must differ
from the independent transcript.

The migration matched the generated Lean definitions, Rust harness,
input and expected bytes, all seven transcripts and seven altered-response
controls. The source checks agreed on eight accepted and thirteen refused
inputs. Another 702 matrices matched the original independent encoder.
