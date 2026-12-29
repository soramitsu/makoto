# Checked prefix and Text writers

Run from the repository root with a Kamotsu from this checkout and the
pinned Lean toolchain on PATH. Build the Lean dependencies in
`formal/lean` first.

```sh
sh formal/native/length_write.sh "$image" "$core" --output "$out"
sh formal/native/length_write.sh "$image" "$core" --output "$out" --benchmark "$executable"
LENGTH_CHECK_LEAN=1 sh formal/native/length_write/test.sh
sh formal/native/release/controls.sh length_write "$image" "$core"
```

The driver snapshots the image and Core and checks the linked slice-copy
dependency with [text_copy.sh](../text_copy.sh). The
[selection](core.json) binds the qualified writer bodies and aggregate
types in declaration order. The lift checks both wrapper calls, all three
width helpers and the success and failure paths of the Text writer. For a
benchmark it resolves the direct call at `_makoto_encode_prepared+0xf4`
to `_mk_fn89` and compares each reached instruction against the library.
Relocated cold handlers can differ.

For each of the ten compact widths and the fixed width, the lift chooses
paths for a cursor past the end, insufficient room and a successful write.
Those 33 representative inputs select the paths. Each symbolic comparison,
store address and digit equation becomes a Lean proof obligation over
the entire class. The [width partition](../release/field_trace/) covers
the unsigned domain. The driver compiles `LengthWriteCandidate` and runs
`leanchecker`. Its intermediate JSON and Lean text require trusted,
locally generated inputs, including the Core selection and model.

The [fixture](fixture.json) was extracted from a local checked build of
Norito with `payload::put_prefix` and `text::copy` kept out of line. This
exercises all 178 reached words. Optimized signed layouts have a different
prefix prologue and the checked lift rejects them. The fixture also checks
four Core or target changes, 18 instruction changes and a final changed
branch that only fails for an unsampled equality. With `LENGTH_CHECK_LEAN=1`
the last edit must reach Lean and fail in `omega`. For the faster source
and mutation checks alone, omit that variable. The test accepts optional
prebuilt `length_write` and `field_trace` executables as positional arguments.
