# Focused countdown replay

The fixture contains the unchanged Ukehi statement and certificate for
`expr::type_expression#s201.termination.1` from a compiler release with
Ofuda pin `8422f20537977768505a1d5b00a6dc2fcfa13248d9312f8a5d7eeae5f1fbff0f`.
Both files end at their final byte with no trailing newline. The production
checker emitted a single contradiction row with 33 signed columns.

Run `sh toolchain/countdown-test.sh target/toolchain/makoto-seed` from the
repository root. This checks the archived input, every matrix cell and
the actual coefficient. It also tests changes to the step equation,
hypothesis polarity, conclusion, receipt identity and wire format.

The opt-in `makoto-derive replay-countdown` mode includes `replay-sliced`
and adds the independent interpretation `makoto-focused-countdown/1`.
After source regeneration it handles a subset of unprepared focused
certificates. It selects whole premises by dependency, checks a positive
integer decrement, abstracts observed list reads and expands the graph.
Only a single complete contradiction row can reach the arithmetic kernel.
A decoded-only count still denotes evidence that this mode did not replay.
The fixture exercises the inner checker separately from source regeneration.
