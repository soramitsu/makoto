# Local observations and return values

From `formal/lean`, use a Kamotsu built from this checkout and an
[exported history](../payload_trace/README.md) including `arena.json`.
Create each output directory once, then check it against the original
inputs and three ordinary and three sanitized C runs.

```sh
driver=audit/NativeProof/local_reports.sh
bash "$driver" --history history --write locals
bash "$driver" --lookup --history history --write lookups
bash "$driver" --evaluation --history history --write evaluation
bash "$driver" --history history --check locals --observe
bash "$driver" --lookup --history history --check lookups --observe
bash "$driver" --evaluation --history history --check evaluation --observe
bash audit/NativeProof/local_origins/test.sh history
```

The local reader follows all 693 descriptors through 548 observations
at 41 sites. Each source edge names its defining step and field.
Transfers snapshot the source before updating any destination byte.
All 16 returned values, including six empty vectors, retain the original
key, assignment, intervening writes and release. The two normalized
layouts must give identical tables. Raw addresses and descriptor bits
stay in temporary files.

The [lookup reader](../lookup_index/src/main.mkt) reconstructs the four
buckets, comparisons and allocation requests for all 35 calls. It checks
the resulting keys, values and capacities before merging the local and
guard indexes with the 92 generated conditions.

The [evaluation reader](../evaluation_index/src/main.mkt) orders 1,523
records, including 134 short-circuit tests. It identifies 182 adjacent
swaps, 162 at the same tick. The independent C observer replays each
swap and compares every ordered list to both live builds. The simulator
uses `--evaluation --expected` to obtain the ordered lists as JSON.

The smoke test checks all eight address-free tables against digests of
the original reports. It also checks that a changed table is rejected
and that existing output directories are preserved.
