# ARM64 observation and access checks

Run `sh formal/native/reconciliation/isa_checks/test.sh` with
`MAKOTO_DRIVER` set to the [self-hosted driver](../../toolchain.sh), or
pass the compiled reader as its first argument. The fixture uses jq and gzip. It checks the 210 observations
across five suites, the ordered SMT-LIB scripts, both report modes,
all 17 original edit words and missing, changed or inconclusive answers.
It also checks that the programs below refuse a file that is not the
linked image, another SLEIGH model and a list of edited words that does
not have 13 different places.

[`silent.sh`](silent.sh) needs no solver and no driver. It runs the shell
programs below, `engine.sh` and `tools.sh` with stand-ins for every
program that they start. Then it silences one call at a time. A program
that ends with 0 and prints nothing must stop the script without a
report. Run it after a change to one of them. It takes a few minutes.

The shell programs here answer the requests again with the native readers
and the Z3 command line. They replaced `isa_crosscheck.py`,
`isa_crosscheck_paths.py`, `isa_sleigh.py` and the commands of
`isa_runtime.py`. [`tools.sh`](tools.sh) builds the readers with `KAMOTSU`,
which checks their obligations. Without it `MAKOTO_DRIVER` builds most of
them unchecked. [`engine.sh`](../pcode_effects/engine.sh)
builds the SLEIGH engine. `UNICORN` is the directory of a Unicorn 2
package with `include` and `lib/libunicorn.a`.

```sh
d=formal/native/reconciliation
sh "$d/isa_checks/tools.sh" "$work/tools"
sh "$d/pcode_effects/engine.sh" SITE_PACKAGES/pypcode "$work/engine"
sh "$d/isa_checks/controls.sh" steps "$Z3" "$work/tools" "$UNICORN"
for suite in safety architecture external relocated; do
    sh "$d/isa_checks/controls.sh" "$suite" "$Z3" "$work/tools" "$work/engine"
done
sh "$d/isa_checks/handler.sh" "$Z3" "$work/tools"
```

The other programs read the linked image and print one JSON report. They
refuse an image, a region or a Sail file with another digest.

| Program | Retired command | Check |
| --- | --- | --- |
| [`steps.sh`](steps.sh) | `isa_crosscheck.py --image` | 16 emulated states for each word and the [symbolic comparison](../symbolic_steps) |
| [`access.sh`](access.sh) | `isa_crosscheck.py --safety` | memory accesses, calls and address spans |
| [`layout.sh`](layout.sh) | `isa_runtime.audit_layout` | object layout for the report of `access.sh` |
| [`paths.sh`](paths.sh) | `isa_crosscheck.py --paths`, `isa_crosscheck_paths.py` | one certificate for each of the 60 paths |
| [`regions.sh`](regions.sh) | `isa_sleigh.py` | SLEIGH and Sail for 1,448 words, with 47 certificates |
| [`relocated.sh`](relocated.sh) | `isa_sleigh.py --relocated` | the shared counter and the Lean proof of the slide |
| [`handler.sh`](handler.sh) | `isa_runtime.py --handler-controls` | the assertion path and its nine edits |

`paths.sh`, `regions.sh` and `relocated.sh` need `PATH_CONTROLS`, the built
[evidence reader](../path_controls). With `--cadical FILE` they write new
certificates to a new directory and check them. Build the evidence reader
and [`symbolic_circuit`](../symbolic_circuit) with `KAMOTSU` for a complete
run. The self-hosted builds give the same bytes but need about a minute
for a large certificate.

[spans.mkt](src/spans.mkt) emits eight queries. [observe.sh](observe.sh) checks each
set of premises for satisfiability before adding the negated conclusion.
Only an ordered list of eight SAT/UNSAT pairs yields the span names.
[access.mkt](src/access.mkt) checks the original instruction at every
edit site and supplies the replacement and restart index. The symbolic
interpreter returns the batch and caller traces and the failure messages.
The reader checks the word counts and expected reasons and hashes the
batch for the report. The live image reader separately binds the image
and all three function bodies to their published identities.

`fixtures/bodies.gz` contains a **modeled batch**, followed by the
77-word adapter and 281-word closure. Only the eight batch edit sites
contain their original words. The other batch instructions are NOPs.
`fixtures/access.json` combines recorded caller observations with
modeled batch observations. These fixtures test serialization, edits
and verdict handling. They cannot establish batch execution or image
identity. That requires the pinned linked image and `access.sh`.
