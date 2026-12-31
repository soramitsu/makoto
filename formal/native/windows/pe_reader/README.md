# PE proposals for the Windows proofs

Prepare `MAKOTO_DRIVER` as in the [portable controls](../README.md#portable-self-hosted-controls).
Run the reader and the independent Lean loader from the repository root.

```sh
PE_LEAN=required sh formal/native/windows/pe_reader/test.sh
```

The portable checks use jq, xxd and shasum. The
[fixture generator](../pe_cases/src/main.mkt) supplies all eight console
images and 56 altered inputs. The [reference hashes](reference.sha256)
cover the exact sorted, compact JSON proposals from the earlier reader.
Each includes the architecture, preferred entry address, initialized
code and data bytes, and the ordered import and relocation slots. The
model expects the four-section LLD layout and a 64 KiB virtual image
limit. The reader limits the input file to 64 MiB.

Run with the pinned Lean and leanchecker on PATH. Omit `PE_LEAN` to run
only the portable checks. The [loader controls](loader.sh) regenerate
the Lean programs for both architectures in a temporary directory.
[PE.lean](../PE.lean) starts from each original file. Lean compares
the result with the proposal, checks changed entry instructions and
rejects a moved entry point. This equality is required for the fixture
proof. Successful parsing alone establishes neither the equality nor
release provenance.
