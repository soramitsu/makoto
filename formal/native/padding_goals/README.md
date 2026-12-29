# SHA padding claims

Run from the repository root with the matching Kamotsu and Lean toolchains
on the executable path. Supply the linked image and its matching Core file.

```sh
sh formal/native/padding_effects/check.sh --emit "$IMAGE" "$CORE"
python3 -B formal/native/saniwa/verify.py --controls padding "$IMAGE" "$CORE" "$OUT"
```

The [observation host](../padding_effects/check.sh) obtains the unique
imported zeroing function and the linked instruction words. It runs the
independent [Core interpreter](../padding_effects/src/source.mkt) with distinct labels for
the initial bytes and register lanes. For tail clearing it supplies every
start from zero through the block size, including the empty suffix.

The [Makoto generator](src/main.mkt) accepts one JSON observation file. It
checks the four function identities, ABI widths, source preconditions and
byte effects, then emits the Lean propositions. Instruction field checks
remain in those propositions so a controlled change can be refuted by Lean.
The mutation command compiles and independently replays eight such
counterexamples. Generating a proposition alone does not prove it.
