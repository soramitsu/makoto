# Compiler observations

Build Kamotsu from this checkout. The [offline test](test.sh) uses a small
synthetic C model, 67 generated text inputs, and independent SHA-256
digests. It accepts an optional path to an already built checker.

`category LEFT RIGHT` compares two generated C fragments with the
same classifier as the complete inventory. Its JSON output is one of
`"identical"`, `"lexical"`, `"renumbered"` and `"other"`. The
branch controls use this command to test captured names and literals.

```sh
d=formal/native/reconciliation
sh "$d/compiler_views/test.sh"
```

For a full run use the [compiler reproduction commands](../runtime-reads.md).
The [host](../compiler_execution.sh) authenticates the model through
[compiler_inputs](../compiler_inputs/README.md), compiles trusted local
code and transports the resulting bytes.
The [handler steps](../handler_host.sh) repeat the symbolic readers of the
instructions. The [run functions](../retail_host.sh) execute the retail
call and compare it with the evidence bundle.
All checker inputs after the mode and optional profile and identity are
file paths. Most modes write one JSON value on success.

| Invocation | Checked evidence |
| --- | --- |
| `index C` | Extract complete named definitions with half-open byte ranges. |
| `tokens C` | Emit an initial LF and one token per line, including quotes. |
| `mapping OLD NEW` | Require a bijective renaming and return only the names that changed. |
| `rename MAP C` | Apply the map at token boundaries and preserve comments and spaces. The output is C source. |
| `targets META` | Check the numbered decoder calls against the reached source names and derive all six groups. |
| `selected GROUPS OLD NEW` | Compare only the selected definitions. |
| `complete GROUPS OLD NEW` | Compare all common definitions and summarize the selected groups separately. |
| `inventory BINDINGS OLD NEW` | Index both C emissions, compare every common definition and require each selected name in both, including the stock dispatchers. |
| `modules PRIOR STATS FILES` | Check dispatch fields and SHA-256 of each regenerated Lean text before running the probe. |
| `dispatch PRIOR STATS FILES PROBE MODEL` | Repeat the preflight, compare probe outcomes and stream hashes and bind the result to the complete model bytes. Only the harness digest may vary. |
| `archived PRIOR STATS FILES PROBE MODEL SAVED` | Reconstruct the same report from expected streams and compare it with the archive without running a stored program. |
| `exports PRIOR CURRENT` | Require the same independently extracted instruction proof exports. |
| `prepare PROFILE SHA BUILD INPUTS` | Check every build input before compilation. Only the model may change. The corrected profile also pins the parent and derived model hashes. |
| `observed PROFILE SHA EXPECTED VERSIONS STATS` | Compare the regenerated version and trace records with the parent report, then produce the profile report. |
| `replay PROFILE SHA EXPECTED VERSIONS STATS SAVED` | Repeat the observed check and compare the saved report. |
| `saved PROFILE SHA EXPECTED SAVED` | Reconstruct and compare a report from authenticated archive metadata alone. |

The [inventory](src/inventory.mkt) works per complete definition.
It distinguishes byte identity, token identity, one-to-one renaming
within each generated name family, and other edits. A renamed symbol
cannot capture a name left unchanged. This syntactic classification
does not imply semantic equivalence.

The corrected profile uses the separately checked wrapper repair in a
temporary build. To replay a local recording, replace `--out DIR --gmp
PATH` with `--archive DIR` and retain `--packet` and `--evidence`.
The evidence root supplies the independent boot and trace reference.

The security replay also supplies a [pinned reader table](../security_packet/readers.json).
The `readers TABLE ACTUAL` mode checks every current entry before returning
the issued reader hashes. The `issued TABLE ACTUAL MANIFEST PIN` and
`current TABLE ACTUAL MANIFEST PIN` modes check the respective reader
lists, canonical bytes and full manifest identity. The caller supplies
the expected digest in a file containing 64 lowercase hex digits. See
[the security audit](../ARM-SECURITY.md) for the precise profile distinction.
