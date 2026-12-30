# Reconciliation release projections

With a Kamotsu built from this checkout, run
`sh formal/native/reconciliation/goal_transitions/test.sh`.
The [catalogue](releases.json) names six release pairs. Its exact hash
is checked in [the command](src/main.mkt). Replaying different fixtures
requires a separate test build. Files supplied by an archive cannot
change the catalogue or the allowed transitions.

| Family | Predecessor | Proved | Same proposition | Changed | Removed | Added |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| carry | baseline | 839 | 826 | 0 | 18 | 13 |
| payment | baseline | 1,162 | 399 | 315 | 130 | 448 |
| room | payment | 1,635 | 0 | 1,052 | 110 | 583 |
| grouped | room | 1,633 | 857 | 58 | 720 | 718 |
| count | grouped | 1,633 | 1,250 | 231 | 152 | 152 |
| delta | count | 1,796 | 1,059 | 208 | 366 | 529 |

### Running a projection

```sh
audit=formal/native/reconciliation
d=$audit/goal_transitions
kamotsu --package "$d" build
checker=$d/target/debug/goal_transitions
"$checker" compare count "$d/releases.json" "$GROUPED_OFUDA" "$COUNT_OFUDA"
"$checker" project count "$d/releases.json" "$COUNT_PACKAGE" "$REGENERATED" "$GROUPED_PACKAGE"
```

Use `compare` for two Ofuda files. The [reader](src/changes.mkt) indexes
unique obligation IDs in decoded byte order and compares the canonical
statements. The two full receipt hashes cover order, metadata and evidence
as well. Carry keeps every shared statement. Payment counts changes to
class, goal or dependencies. Capacity changes every shared goal and proof.
Grouped and count-first require fresh proofs, and delta allows changes to
the span as well. Each family checks the affected functions.

Use `project` for a package with a built release, the independently
regenerated source directory and the previous built package. The
[projection](src/projection.mkt) checks all four sources, the source-tree
digest, artifact, Core, build identity, proof profile, empty assumptions,
proof counts, status, evidence filenames and canonical receipt before
reporting the differences. It does not replay evidence by itself.

### Replaying the archive

The [launcher](../carry_run.sh) freezes inputs and tools and invokes
the independent benchmark generators. The [release checks](../batch_release/README.md)
bind the evidence and verify the locked rebuild and linked function.
The capacity variant
regenerates payment first. Use the original 844-goal package as the base.

```sh
bash "$audit/carry_run.sh" --variant room --base run --payment pay-run \
    --archive room-run --tools "$TOOLS" --output room-replay.json
for family in grouped count delta; do
    bash "$audit/carry_run.sh" --variant "$family" --archive "$BUNDLE" \
        --tools "$TOOLS" --output "$family-replay.json"
done
```

Choose a bundle containing the specified release, its predecessor and
`run`. Use the matched trusted tools for that release. The host builds
the checker from the current checkout with `KAMOTSU` or the binary on PATH.
The Lean and linked-image checks have their own [commands](../README.md).
