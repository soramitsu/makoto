# Release frame effects

The native checker decodes two inlined store instructions, reconstructs
the stack at both rejection entries and describes the required effects
of a successful prepared encoder call. The shared symbolic worker in
[prepared_frame.py](../../prepared_frame.py) supplies the actual
registers, branch conditions, stack values and memory events. Its path
samples select cases. The resulting Lean goal compares symbolic values.

The checker requires one compact prefix store per byte, followed by the
prefix CRC and, for nonempty text, the copy CRC. It uses
`std::byte_ranges::claim` to check that every header byte is written
exactly once, in any order. The padding call must appear exactly once
for padded output and must be absent otherwise.

Run the fast check from the repository root.

```sh
sh formal/native/release/frame_effects/test.sh
```

The two fixtures record store offsets, widths, value widths and call
argument counts from the release String benchmark with SHA-256
`e1a2f6342c4d04afa980c3a910c505b98f35d8e7f1e99138b9d3667f5ac53cb5`.
The actual instruction examples are word 4 of `_mk_fn42` and word 115
of `_mk_pending_read_29_1`. The fixture checks the generated equations,
overlapping and omitted writes, CRC order, padding and uncontrolled
writeback. It does not run Lean.

For the real machine paths, supply the benchmark and a fresh work
directory. Pass the archive's frame directory as a final argument to
reuse old LRAT files after comparing the regenerated DIMACS formulas.

```sh
encoder=formal/native/release/encoder
mkdir -p "$work/binder"
cp -R "$encoder/Kamotsu.toml" "$encoder/src" "$work/binder/"
kamotsu --package "$work/binder" build
sh "$encoder/observe.sh" "$work/binder/target/debug/encoder_binding" frame "$benchmark" \
  "$work/report.json" "$work/frame" "$work/observations.json"
python3 -B formal/native/prepared_frame.py --mutations --release "$benchmark"
```

The full encoder command, including the preflight and CRC proofs, is
documented in [the encoder checks](../encoder/README.md).
