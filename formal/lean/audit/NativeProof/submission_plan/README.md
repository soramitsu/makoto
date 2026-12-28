# Per-file stdio call plans

From `formal/lean` after exporting the [table history](../payload_trace/README.md),
run the small binary fixture and exercise the C calling sequences.

```sh
a=audit/NativeProof
sh "$a/submission_plan/test.sh"
bash "$a/local_submission_controls.sh" --history history --all-swaps
bash "$a/local_c_direct_live.sh" --history history --first-refusal
bash "$a/local_c_second_live.sh" --history history --controls
```

The Makoto program reads independently validated arena, plain search, reply,
transfer and lookup files. It predicts the exact primitive, payload and
call boundaries in each file. Matching the bytes alone would miss swapping
`printf` and `fputs` or moving a byte between neighboring calls. The two
controls make these changes while preserving the files and LF order.
The descriptor, readback and byte interleaving checks run separately.

The `plan` command emits records with a one-byte primitive, a zero descriptor
placeholder, a destination byte, a little-endian 16-bit length and the
corresponding payload. `check` and `controls` take the observed binary stream
before the five files. The `expand` command processes a batch of predicted
lines for the refusal tests. Each input record carries a start and exclusive
stop in place of the primitive and descriptor. A stop of 255 selects the
rest of the line. Open, append and close requests have empty payloads.
