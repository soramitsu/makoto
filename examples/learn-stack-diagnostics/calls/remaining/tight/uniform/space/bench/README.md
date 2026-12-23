# Native peak and room benchmark

The release executable first checks three **synthetic** completions
of the published aggregate. It reports the number of heads, minimum
credit, maximum retained bytes, previously charged peak, origin
budget, maximum additional peak, minimum provider-entry room and
worst paired shortfall, in that order.

```text
synthetic 1635 0 1488 1488 1488 0 0 0
synthetic 1635 0 1488 1488 1488 64 0 64
synthetic 1635 0 1488 1488 1552 64 64 0
```

Every synthetic head starts with 1,488 bytes occupied and none
reserved. The experiment uses nine zeros in the first row and
`[0, 16, 32, 48, 64, 48, 32, 16, 0]` in the other two. The first
four numbers are fixed parameters taken from the aggregate.
The fixture intentionally assigns the limiting values to every
head. It contains no observations of XNU providers.

## Timed scans

A separate fixture has 3,715 synthetic cases. The first has peak
256 and room 384. The second has peak and room 32. The last has
peak 96 and room 80. All others have peak 128 and room 160. Each
pass checks that the maximum peak, minimum room and largest paired
shortfall are respectively 256, 32 and 16 bytes, and verifies all
three witness indices. Heap setup and the initial demonstration are
outside the timer.

Each output line after the demonstration gives samples per case,
passes per batch and elapsed milliseconds. Four batches per size
in each of three launches gave the following results on a shared
M2 Ultra. The workload varied substantially during the run.

| Samples per case | Samples per pass | Passes per batch | Range in ms per batch | Median µs per pass |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 11,145 | 2,048 | 129–873 | 294.19 |
| 65 | 241,475 | 256 | 215–677 | 1,671.88 |

A pass scans all cases and samples once with no dynamic allocation
in the scanner. The 512 KiB limit applies only to the benchmark
process. Running it under that limit cannot establish a provider's
stack bound.

## Reproduce

Use the same shell after [staging the packages](../README.md#reproduce).
The unreviewed release uses stage S0. Check the Ofuda and executable
against the source in the checkout and compare both files after a
locked rebuild.

```sh
b="$s/bench"
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/spacebench"
printf '%s\n' '[capabilities]' 'allow = ["alloc","io","time"]' > "$out/policy.toml"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha"
kamotsu --package "$src/$u/space/bench" verify --unreviewed --policy "$out/policy.toml" "$bin.ofuda" "$bin"
kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
shasum -a 256 -c "$out/first.sha"
for i in 1 2 3
do
    (ulimit -s 512 && "$bin") > "$out/time$i"
    cat "$out/time$i"
done
```

The driver exits with code 3 on demonstration failure, 1 on a
failed short scan or 2 on a failed long scan. A successful run
returns zero.
