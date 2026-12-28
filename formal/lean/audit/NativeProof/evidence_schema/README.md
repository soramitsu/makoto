# Reading the production certificate schema

The Makoto reader checks the Rust certificate declaration, canonical
writer, preparation guards and component dispatch. Its reference
[token sequences](guards.rs.in) and [profile constants](profiles.rs.in)
are independent of the source being inspected. Review changes to those
inputs together with the evidence decoder and reader audits.

To compare all three linked reports, follow the
[coverage instructions](../linked_coverage/README.md). To inspect the
schema alone, build in a temporary directory from the repository root.

```sh
d="$PWD/formal/lean/audit/NativeProof/evidence_schema"
work=$(mktemp -d)
cp -R "$d/Kamotsu.toml" "$d/src" "$work/"
kamotsu --package "$work" build
"$work/target/debug/evidence_schema" schema "$PWD" "$d"
"$work/target/debug/evidence_schema" coverage "$PWD" "$d"
```

The first mode emits ordered translation names, their composite subset
and the step operand map. The second emits sorted wire names and the
rules-2 profile registry. The reader compares a restricted token
projection with ASCII identifiers, quoted literals and line comments.
It does not implement the Rust grammar or verify the semantics of the
selected rules.

The [dispatcher](../evidence_decoder) uses an internal `declarations`
mode before checking the complete Rust replay flow, which permits
changes to diagnostic wording. The wire and coverage observers retain
their own stricter comparisons of the selected source fragments.
Both modes used by those observers agreed with the previous reader on
7 accepted and 60 rejected Rust source trees. All 640 examples agreed
in the interpreter and native code, 2,929 goals replayed in the frozen
verifier and the locked executable and Ofuda matched byte for byte.
