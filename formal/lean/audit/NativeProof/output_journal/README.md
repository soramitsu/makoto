# Completion order across the five stdio destinations

Run from `formal/lean` using a Kamotsu built from this checkout.

```sh
bash audit/NativeProof/local_output_controls.sh
lake env python3 -B audit/NativeProof/kvstore_controls.py --lean --export-history history
bash audit/NativeProof/local_output_controls.sh --history history --all-swaps
```

The standalone C fixture starts two lines, finishes three others, then
completes the pending writes. It also exercises 11 stdio errors. The live
controls use the existing C capture host to obtain independent table,
arena, search, transfer and lookup observations. Each run includes an
ordinary C build and an ASan and UBSan build.

The Makoto program inserts the observer, predicts when each LF arrives
and compares the exact bytes with each destination. The metadata input
to `schedule` and `observe` is a JSON array containing the operation names,
lookup phases, timeline, probes, reads, arena events, field observations,
cleanup and reuse flag in that order. The five raw files follow the
journal in arena, plain search, reply, transfer and lookup order.

In the live C controls the native tool moves the search and ownership
writes at the source sites. It checks that the reordered schedule still
projects to all five captured files and that the normal schedule rejects
it. The `--all-swaps` run also exchanges every adjacent pair of lines going
to different files. Each swap must pass with the corresponding changed
schedule and fail with the original one. The counts per build are 1,004
for System, 1,005 for Reuse and 1,004 for Fresh.
