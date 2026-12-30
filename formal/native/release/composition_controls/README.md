# Composition mutation checks

Run the [driver](../composition_mutations.sh) with the checkout's Kamotsu,
the Lean toolchain pinned in `formal/lean` and the proof archive.

```sh
release=formal/native/release
sh "$release/composition_mutations.sh" "$archive"
sh "$release/composition_mutations.sh" --index-replays "$index" --image "$image" --core "$core"
sh "$release/composition_controls/test.sh"
```

The [generator](src/main.mkt) reads the [archive layout](sources.json)
or a relative or absolute manifest. It deletes three site records,
changes a callee, caller and target, and adds an inconsistent reachability
claim. Seven more cases alter the proof inventory, a report hash, the
image identity, Core tables, a function contract, the source certificate
and the independent verifier transcript.

The [replay driver](../guard_inventory/replay.sh) passes those bytes through the
same collection and indexing functions used by the proof suite. Makoto
requires the unmodified call-site inventory to succeed and each edited
case to fail for the intended reason.

When the manifest includes a revision receipt, the checker also supplies
a substituted Git tree identity. With protected-guard reports it swaps
two failure PCs, deletes one typed guard, changes the linked proof hash,
and replaces one exact branch word with an ARM64 NOP in the generated Lean
table. Keep the `protected-guards` archive beside the manifest and retain
the original compiled dependencies. The final edit must fail by a false
`decide` result. A missing dependency or unrelated elaboration error fails
the test.

The standalone test supplies small synthetic records and checks the edits
and diagnostic classification. Run the archive commands to exercise the
actual proof engines.
