# ARM64 observation and access checks

Run `sh formal/native/reconciliation/isa_checks/test.sh` with a Kamotsu
built from this checkout, or pass the compiled reader as its first
argument. The fixture uses jq and gzip. It checks the 210 observations
across five suites, the ordered SMT-LIB scripts, both report modes,
all 17 original edit words and missing, changed or inconclusive answers.

The shell programs here answer the requests again with the native readers
and the Z3 command line. [`tools.sh`](tools.sh) builds the readers.
[`engine.sh`](../pcode_effects/engine.sh) builds the SLEIGH engine for the
last two suites.

```sh
d=formal/native/reconciliation
sh "$d/isa_checks/tools.sh" "$work/tools"
sh "$d/pcode_effects/engine.sh" SITE_PACKAGES/pypcode "$work/engine"
for suite in safety architecture external relocated; do
    sh "$d/isa_checks/controls.sh" "$suite" "$Z3" "$work/tools" "$work/engine"
done
sh "$d/isa_checks/handler.sh" "$Z3" "$work/tools"
sh "$d/isa_checks/access.sh" "$Z3" "$work/tools" "$image" --mutations
```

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
