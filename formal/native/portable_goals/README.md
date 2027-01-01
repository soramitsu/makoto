# Portable Saniwa goals

The [Makoto emitter](src/main.mkt) receives a compact JSON file containing
observations and the reviewed Lean templates. It prints the goal table as
JSON, or a complete Lean module for the concrete span bridge. A rejected
input leaves stdout empty. The [evidence launcher](../saniwa/native_evidence.sh)
runs this path for production and again for independent replay, and passes
the goals to the [Saniwa program](../saniwa/linked_proofs/main.mkt).

The [entry reader](../saniwa/native_entries/README.md) binds observations
to the Mach-O entries and canonical Core. The independent symbolic
interpreters supply only the requested scalar, width or CRC terms.
Passing a hand-written JSON file checks generation alone.

- The [entry profile](../saniwa/entries.json) lists mandatory Unit leaves,
  the Core kernel and additional scalar entries, optional rotate widths,
  prefix widths and the CRC step. For Unit entries the emitter checks the
  two-word shape and the observed closed signature. It checks the export
  address and the body of main. The scalar schema counts the extra memory
  binders. The width and CRC schemas count only value binders.
- A guard row contains six instructions, the failure call, both PCs and
  the spill displacement modulo 2^64. The emitter checks the complete set
  of protected functions and reconstructs the register updates and two
  branches. The [controls](../saniwa/counterexamples/README.md) refute a changed
  comparison, branch condition and call target in Lean.
- For each span caller the adapter executes all 24 combinations of layout,
  failure, length mark and callee outcome. The emitter binds the signed
  state update, validates the Core forwarding chain and derives the compact
  mode from the comparison. It uses the same expressions in the transfer
  proposition and the heap-effect theorem.

Run the [standalone tests](test.sh) with a current Kamotsu, jq and shasum.
For a linked comparison set IMAGE and CORE to matching absolute paths.
Run from the repository root with the pinned Lean toolchain on PATH.

```sh
export KAMOTSU="$PWD/target/makoto/bin/kamotsu"
formal/native/portable_goals/test.sh
work=$(mktemp -d)
for family in scalar guards widths crc-step spans span-transfer padding; do
    sh formal/native/saniwa/verify.sh --emit "$family" "$IMAGE" "$CORE" > "$work/$family.json"
done
sh formal/native/saniwa/length_loop.sh "$IMAGE" "$CORE" > "$work/loops.json"
sh formal/native/saniwa/tail_goals.sh "$IMAGE" "$CORE" > "$work/tails.json"
sh formal/native/saniwa/verify.sh --controls guards "$IMAGE" "$CORE" "$work/guard-controls"
```

Use [the native evidence procedure](../README.md#replay-native-evidence-in-saniwa)
to bind those claims to the source certificate and replay the A2 terms.
The [length loops](../length_loops/src/main.mkt),
[tail calls](../tail_goals/src/main.mkt) and
[padding helpers](../padding_goals/README.md) have their own emitters.
