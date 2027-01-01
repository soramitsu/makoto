# Linked Text memory calls

The [driver](../utf8_progress.sh) in its `imports` mode reads the three Text functions,
the public UTF-8 wrapper, and the SIMD validator, word scanner and block
helper from the linked image. It also supplies the Flow stack depths.
Makoto follows calls and external tail branches from the four roots,
checks the memory-call inventory and renders the Lean proofs.

The constructor, assignment and copy proofs bind the instructions that
set up the Darwin call arguments. The validator and word proofs compute
the reachable instructions from the two entry outcomes and check the
excluded calls. Lean checks the actual instructions and stack depths in
each proposed interval. The independent Text and UTF-8 interpreters still
check their respective function results.

The [fixture](fixture.json) comes from linked image
`2b1150f4de4057b829f617219b8e24a08ff7dfcab16d70d21ad49e19c3a84e89`.
Its report lists seven memory calls and five internal transfers. Three
fallback transfers are unreachable under the declared entry conditions.
The validator retains 150 instructions and the word scanner retains 161.

Run from the repository root with the checkout's Kamotsu and the Lean
toolchain pinned by `formal/lean`. The fixture uses jq and shasum.
Setting `TEXT_CALLS_CHECK_LEAN=1` also checks the generated module and
confirms Lean rejects a change to the assignment count register.

```sh
TEXT_CALLS_CHECK_LEAN=1 formal/native/release/text_calls/test.sh
sh formal/native/release/utf8_progress.sh --mode imports \
    --image "$IMAGE" --core "$CORE" --out "$work/text-calls"
```

The native executable takes the observation followed by the Text
imports model and the seven templates in the order used in
[the test](test.sh). It emits the call records on the first line and
the exact Lean source on the remaining lines. The observer publishes
`text-imports.json` after the scoped checks, Lean and leanchecker succeed.
