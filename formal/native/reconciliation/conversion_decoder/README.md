# A64 scalar conversion decoder

The [source reader](src/clauses.mkt) matches each of the 14 Sail decoder
bodies and its adjacent FPSIMD clause. It checks all six fault locations,
all six fields of the clause, and each of 56 calls to the execution
function. [Route selection](src/routes.mkt) starts at SEE zero and walks
the A64 root and group in order. A partly matching earlier clause that
tests a register bit prevents the inference for all register pairs.

[The observer](src/bindings.mkt) substitutes a recorder for the execution
body. The [process host](../integrated_float_trials.py) supplies the
independently extracted source and C tables, checks the pinned translation
and link, and invokes Clang and Lean. The first-match check covers the
final source root guard even though the generated last arm is unconditional.

[The decoder](src/forms.mkt) uses
[`std::bit_patterns::completions`](../../../../std/bit_patterns.spec.mkt)
to expand each mask in source order, leaving the two low register fields
clear. It emits 129 seeds with two JSCVT settings and four FPCR rounding
modes. The C probe checks every one of 1,024 register pairs, including
the selected destination and source numbers. A seven-byte reply stands
for that group of identical remaining fields, or its undefined location.
The reader produces the reachable calls, counts and Lean rows. The
[full execution trials](../float_trials/README.md) independently check
conversion arithmetic.

## Reproduction

Run the fixture with a matching Kamotsu and makotoc from this checkout.

```sh
sh formal/native/reconciliation/conversion_decoder/test.sh
```

The fixture repeats the shared decoder body at the original line numbers,
uses all 14 conversion clauses within a reduced group, and supplies the
complete 1,032 replies. It compares the resulting inputs, report data,
reached calls and Lean module against digests from the old reader.
It also exercises 31 malformed or changed inputs. To use an existing
executable, supply its path after `test.sh`.

With the paths from the [joint build](../integrated.md), run either the
archive check or a fresh qualification.

```sh
python3.12 -OBS "$d/integrated_float_trials.py" --run-decoder \
  --packet "$packet" --arm "$arm" --effects "$effects" --archive "$archive/float"
python3.12 -OBS "$d/integrated_float_trials.py" --run-decoder \
  --packet "$packet" --arm "$arm" --effects "$effects" --gmp "$gmp" \
  --lean-bin "$leanbin" --out "$work/float"
```

## Comparison limits

The recovered C listing predates the issued link. The local compile
needed the old exception union spelling in a private copy of the observer.
It executed 1,056,768 cases. All 660 successful replies agreed directly.
The other 372 replies reported the corresponding undefined locations
two lines later in the older file. Adjusting those line numbers on a
comparison copy reproduced the expected 7,224 bytes. The production
reader rejects those earlier locations.

The source comparison used 22 pinned Sail files, the regenerated 3,909
decoder site records and the matching normalized execution projection.
The full 575-row FPSIMD and ten-row A64 tables agreed after aligning
the older dispatch definitions. Only the private comparison used the
four reconstructed helper digests. The readers matched all ten archive
files including report SHA-256
`165551a9a5084802b11294cdb5ddb126b1ef0c736ab45003314d676da646d368`.
Lean 4.30.0 and leanchecker replayed both modules and seven audited
declarations. Lean rejected all six false claims. The readers rejected
222 paired source, request, ABI and observation edits. The native binding
check rejected 35 further changes. Reproducing the issued probe, helper
and link identities still needs the original C model and toolchain.
