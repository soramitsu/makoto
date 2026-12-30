# Translation registers and security fields

This package takes the readers of the Arm translation registers out of the
Sail source and out of the generated C, reads both as programs, and writes
the Lean module `RegisterTables`. It is the native form of
`translation_registers.py`, which stays until `regenerated_projection.py`
stops importing it. The same extraction serves the
[security decisions](../ARM-SECURITY.md). Their control flow is read by
[translation_tables](../translation_tables/README.md).

[register_projection.sh](../register_projection.sh) runs the complete
projection. It starts [compiler_views](../compiler_views/README.md) for the
function index of the model and [register_paths](../register_paths) for the
mode functions and the Sail library.

```sh
d=formal/native/reconciliation
sh "$d/register_projection.sh" project V8_BASE_SAIL IMPDEFS_SAIL MODEL_C SAIL_LIB >registers.json
sh "$d/register_projection.sh" witness registers.json context.json >RegisterTables.lean
sh "$d/register_projection.sh" trials parts.json edits.json >outcomes.json
```

`context.json` comes from `translation_tables context project`. The driver
uses the executables in `PROOF_READERS` when that directory is set and builds
missing ones as described in [proof_host.sh](../proof_host.sh).

| Command | Output |
| --- | --- |
| `parts BASE IMPDEFS MODEL SPANS` | the declarations and functions of both sides |
| `modes PARTS` | the mode functions for `register_paths`, one JSON object on each line after its form |
| `project PARTS ANSWERS RUNTIME` | both programs, the caller fields, the scratch cells, the digests and the outcome of 53 controls |
| `trial-modes PARTS EDITS`, `trials PARTS ANSWERS EDITS` | the same for any list of edits `[generated,label,part,old,new]` |
| `runtime RECORD` | the library record, for `register_paths verify` |
| `witness RECORD CONTEXT` | the Lean module |
| `security-parts BASE IMPDEFS MODEL SPANS` | the parts of the security decisions and the places of their assertions |
| `security PARTS PREVIOUS` | the field layout and the reads of the caller. `PREVIOUS` has the members `registers` and `context` |
| `security-trials PARTS PREVIOUS EDITS` | the answers for changed declarations, null for other edits |

`SPANS` is the output of `compiler_views index MODEL`. `ANSWERS` is an array
with what `register_paths` prints for each line of `modes`, null for a
refusal. `RUNTIME` is the output of `register_paths project`.

* [parts.mkt](src/parts.mkt) finds each declaration once.
* [words.mkt](src/words.mkt) compares a body with a template word by word.
* [programs.mkt](src/programs.mkt) reads the register programs.
* [controls.mkt](src/controls.mkt) changes one part at a time.
* [security.mkt](src/security.mkt) reads the fields of the security state.
* [witness.mkt](src/witness.mkt) checks a record and writes the module.

A reader stops with a text on the standard error and status 1. The witness
also refuses records with values of another type, which ended the Python
reader with an internal error.

## Check

```sh
sh formal/native/reconciliation/register_tables/test.sh
```

The test needs jq and `KAMOTSU` pointing to a compiler built from this
checkout, or takes a built executable. Its sources are the Sail lines and C
functions that the readers select, from Arm v9.4-A and a control model. See
the [notices](../REGISTER-SOURCE-NOTICES.txt) for their terms. The digests,
outcomes and refusals in the test and in [cases.json](fixtures/cases.json)
come from the Python readers.
