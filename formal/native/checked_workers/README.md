# Checked instruction workers

[The checked replay](../checked_replay/) snapshots the candidate and
replays the source proof. Its [process adapter](run.sh) runs the linked
checkers and hands their observations to [the group builder](src/groups.mkt).
The builder checks the scalar evidence against the exact Core and image,
requires an empty capability closure for Unit leaves and preserves the
order of the 30 result families used by the [inventory](../inventory/).
It requires the earlier callee proofs before accepting the corresponding
callers. The two frame word operations specifically require scalar proofs.

The [packet builder](src/packets.mkt) projects the retained function
ranges, entry adapter, span copy imports, array paths and collection
wrappers. The [module adapter](replay.sh) submits generated Lean to
both the compiler and `leanchecker` before returning any counts. Python
supplies the remaining independent scalar, closed fixture and timed frame
observations. Inspect individual groups on a checked Darwin build with
a current Kamotsu and the pinned Lean libraries.

```sh
sh formal/native/checked_workers/replay.sh array_proofs \
  "$work/rebuild/library.dylib" "$work/rebuild/library.core.json" "$work/arrays"
sh formal/native/checked_workers/replay.sh write_prefixes \
  "$work/rebuild/library.dylib" "$work/rebuild/library.core.json" "$work/prefix" \
  "$work/string-benchmark"
```

The portable command below exercises the packet and group interfaces on
small fixtures. It covers partial paths, changed images, capability and
callee refusals, the private formatter cache, mismatched definitions
and incomplete timed observations. It does not reproduce the Darwin
proof archive.

```sh
sh formal/native/checked_workers/test.sh
```
