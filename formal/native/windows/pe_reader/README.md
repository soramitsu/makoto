# PE proposals for the Windows proofs

Build the reader with Kamotsu from this checkout. From the repository
root run

```sh
sh formal/native/windows/pe_reader/test.sh
python3 -B -m unittest discover -s formal/native/windows -p compare_tests.py -k PETests
```

The first command uses jq, xxd and shasum. The
[fixture generator](../pe_cases/src/main.mkt) supplies all eight console
images and 56 altered inputs. The [reference hashes](reference.sha256)
cover the exact sorted, compact JSON proposals from the earlier reader.
Each includes the architecture, preferred entry address, initialized
code and data bytes, and the ordered import and relocation slots. The
model expects the four-section LLD layout and a 64 KiB virtual image
limit. The reader limits the input file to 64 MiB.

Run the second command with the pinned Lean and leanchecker on PATH.
[PE.lean](../PE.lean) starts from each original file. Lean compares
the result with the proposal, checks changed entry instructions and
rejects a moved entry point. This equality is required for the fixture
proof. Successful parsing alone establishes neither the equality nor
release provenance.
