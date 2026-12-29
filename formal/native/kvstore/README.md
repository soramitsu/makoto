# Linked kvstore audit

On Darwin ARM64, use Xcode, Lean 4.30.0 and a Kamotsu built from this
checkout. The [store reproduction](../../../docs/native-proof-tasks.md#owned-values-in-kvstore)
describes the separate release and Core observer. Pass the exact compiler
that produced the release as `--kamotsu`. The adjacent executable must
have the same basename as its Ofuda.

```sh
export KAMOTSU="$(command -v kamotsu)"
bash formal/native/kvstore/verify.sh --package "$out/store" \
    --kamotsu "$out/kamotsu" --ofuda "$out/store/target/release/kvstore.ofuda" \
    --traces "$out/traces.json" --lean --mutations \
    --report "$out/linked-execution.json" --export-proofs "$out/linked-proofs"
```

The report and proof destinations must be new. Omit `--lean` and
`--export-proofs` together to skip Lean replay. Omit `--mutations` to
skip the ten trace edits, four linked image edits and twenty ownership
edits. The [shell host](verify.sh) stages files and runs the toolchain.
It never launches the demo or a changed image.

The [store checker](store_audit/src/main.mkt) binds the verifier output,
release bytes and Core traces. The [listing reader](listing/src/main.mkt)
checks the Xcode disassembly and fixups against the image. The
[simulator](simulator/src/main.mkt) interprets reached ARM64 instructions
with modeled host calls. The [read checker](read_audit/README.md) and
[ownership checker](ownership/src/main.mkt) independently inspect each
run. Lean and leanchecker check the generated read and
[history](history_audit/src/main.mkt) modules when requested.

This is a finite comparison for 29 allocation outcomes. The Xcode
observations and host model remain assumptions. See the
[qualification inventory](../../../docs/arm64-qualification-inventory.md#store-demo)
for coverage and open work.

Run the portable fixtures with `jq` and `xxd` installed.

```sh
for tool in listing simulator ownership read_controls history_audit store_audit; do
    sh "formal/native/kvstore/$tool/test.sh"
done
```
