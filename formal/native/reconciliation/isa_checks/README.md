# ARM64 observation and access checks

Run `sh formal/native/reconciliation/isa_checks/test.sh` with a Kamotsu
built from this checkout, or pass the compiled reader as its first
argument. The fixture uses jq and gzip. It checks the 210 observations
across five suites, the ordered SMT-LIB scripts, both report modes,
all 17 original edit words and missing, changed or inconclusive answers.

Use the [symbolic environment](../README.md) to exercise the live readers.

```sh
d=formal/native/reconciliation
"$py" -OB "$d/isa_crosscheck.py" --controls safety
"$py" -OB "$d/isa_crosscheck.py" --safety --image "$image" --mutations
```

[spans.mkt](src/spans.mkt) emits eight queries. The Z3 host checks each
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
identity. That requires the pinned linked image and the second command
above.
