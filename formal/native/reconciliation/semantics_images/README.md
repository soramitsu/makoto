# LLVM text to Lean tables

This package turns selected functions of a clang `-O0` listing into the
program data of two Lean modules. It replaces `semantics_image.py` and
`semantics_flags_image.py`. The first line of each table still names the
script that defined it, because recorded reports contain the digest of the
whole table.

| Image | Module | Functions |
| --- | --- | --- |
| `bodies` | `SemanticsImage` | five execution bodies, three SEVL decoders and what they call |
| `flags` | `SemanticsFlagImage` | five flag and PAN decoders and what they call |

```sh
semantics_images pinned bodies MODEL SAIL FAILURE
```

The three files are the uncompressed listings of the model, `sail.c` and
`sail_failure.c`. `pinned` requires their recorded digests. `extracted` is
for the reduced and edited listings that
[semantics_bodies.sh](../semantics_bodies.sh) and
[semantics_flags.sh](../semantics_flags.sh) build. The output is a JSON
object with the Lean `source` and a `summary` of its symbols, cells,
strings and functions.

* [scan.mkt](src/scan.mkt) reads the tokens of the closed grammar.
* [listing.mkt](src/listing.mkt) finds the functions and definitions.
* [image.mkt](src/image.mkt) lowers one instruction at a time, in order.

A line outside the grammar stops the run with its text. The reader also
checks alignments, labels, field offsets, call signatures and the exact
failure path of `sail_assert`. Names and digits are ASCII.

## Check

From the checkout, with a Kamotsu built from it, run

```sh
sh formal/native/reconciliation/semantics_images/test.sh
```

The test needs jq and takes an optional executable path. It compares both
tables and summaries with the output of the Python readers. Each entry of
[cases.json](fixtures/cases.json) changes one line. The expected refusal or
table digest was recorded with the Python readers too.

The fixtures are test inputs. `model.ll` holds the reached functions from a
retained listing of the generated model that is not the pinned one. Two
`sail_match_failure` calls are removed, because neither reader accepts them.
`sail.ll` and `sail_failure.ll` are small stand-ins compiled from the
prototypes in the Sail headers. A run on the pinned listings needs the
folder in [the full command](../semantics_bodies.md#reproduction).
