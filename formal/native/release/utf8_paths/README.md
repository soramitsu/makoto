# Linked UTF-8 scanner checks

Run the fixture with a Kamotsu built from this checkout and the repository
Lean toolchain on PATH.

    UTF8_CHECK_LEAN=1 sh formal/native/release/utf8_paths/test.sh

The fixture uses the 2,810-obligation Norito source built with Makoto
revision 3c40b9a8. `words.hex` is the private scanner body. The files `validators.json`
and `words.json` preserve the relevant Core clauses and numeric specification IDs,
omitting source locations, type annotations and unrelated declarations.

* `validators` checks the result clauses of both public validators.
  `words` checks both private bounds and the call to the scan predicate
  with initial history zero. It reruns two changed source terms and
  emits the four changed words for independent execution.
* `block` verifies the exact generated declarations against the Ofuda's
  definitions identifier. It changes each mask in `sf_block_ok` once and
  emits the two Lean counterexamples for overlong and out-of-range input.
  `audit-result` and `audit-word` pin the endpoint names and which
  axiom check admits a reflected bit-vector proof.
* `assign` binds the 40 reachable assignment instructions to the observed
  length shift and store offset. It prepares 17 word changes for the
  [independent evaluator](../../text_object) and renders both Lean
  modules using the [signed Core clauses](../signed/README.md).
  [The machine fixture](assign.hex) contains all 87 instruction words.
* `samples` specifies the scalar cutpoints, live registers and inputs.
  The [independent interpreter](../../utf8_machine/src/scalar.mkt) executes
  every byte at each cutpoint and records the observed target and live
  registers. The pinned sample list checks the order of those rows.
* `rows` checks the cursor and remaining count, compares all three
  continuation lengths, and renders the observed intervals and SIMD
  tables as Lean. The 17,664 scalar observations include 3,840 lead
  bytes, 13,056 second bytes and 768 continuation cases.
* [`modules`](src/main.mkt) prepares the ten validator modules in import
  order. It inserts the two axiom audits and the independently generated
  scalar table. The host replays each module with Lean and `leanchecker`,
  including the separate full-word LRAT check.
* [`receipt`](src/evidence.mkt) rechecks the linked image and canonical
  Core, finds the public postconditions in Ofuda order and compares the
  proposed module sources with the compiler's resolved objects. The four
  outputs bind the packed word proof, public validator, private scanner
  and Text assignment. The assignment receipt checks all 17 changes
  against their observed instructions. The fixture reverses each edit,
  exercises the four receipt forms and rejects 17 damaged inputs.

Each line in `observations.txt` gives a repeat count and hexadecimal
bytes. A third column supplies an incrementing final register byte.
The fixture compares the original sample inputs, control edits and Lean
source. The optional Lean step checks the standalone table definitions.

To check the public proof and its private scanner dependency with a
matching signed archive, use the [release instructions](../../README.md)
to prepare the inputs. Build the support modules before the standalone
block check, then run the proof commands from the repository root.

    (cd formal/lean && lake build Makoto.Prelude Makoto.Proof.Termination Makoto.Proof.Seq Makoto.Proof.Word Makoto.Utf8Pairs)

    sh formal/native/release/utf8_block_source.sh "$inputs" "$out/block"
    sh formal/native/release/utf8_result.sh "$inputs" "$out/public"
    sh formal/native/release/utf8_result.sh --words "$out/public" "$out/words"

The first command isolates the signed eight-byte predicate, its LRAT
replay and both changed masks. The public proof includes the same checks.
The last invocation uses the completed public proof directory, checks
the private scanner against the same image and Core, and runs the four
machine edits through the independent evaluator. Its receipt includes
the source fingerprints for the host, interpreter, checker and Lean module.

The public proof refuses inputs that change while it runs, also when its
own copy changes in the same way, and a program that prints nothing. To
test this with a matching signed archive, put the pinned Lean on PATH. A
recorder replaces its proofs.

    sh formal/native/release/utf8_paths/inputs.sh "$inputs"

The [driver](../utf8_result.sh) needs Bash for process substitution and
starts it when called through `sh`. Fingerprint names are relative to
`formal/native`.

## Owned Text assignment

Run the signed assignment against the same public receipt.

    sh formal/native/release/text_assign_result.sh "$out/public/utf8-result.json" "$out/assignment"

The proof preserves the input heap on refusal. On success it identifies
the stored length and all copied bytes. The control lowers the first
Core limit to 65,534 and proves disagreement on 65,535 ASCII NULs.

The paired replay on the signed image beginning `2b1150f4` matched the
24 resolved public modules and 26 assignment modules. The public check
covered all 2,810 source obligations and 51 postconditions and rejected
25 machine edits. The private scanner checked 176 instructions and
rejected four machine edits and two changed source terms. The assignment
check rejected 17 machine edits. The generated proof sources, objects and
logs matched byte for byte. Proof directory names and verifier source
fingerprints change across runs and are checked against each run's files,
including the downstream links to the public receipt.

## All eight byte lanes

The [lane checker](src/lanes.mkt) extends the assignments from the
[independent Core interpreter](../../core_model/) with a predicate
for every byte. It looks back up to three bytes into the preceding word
and tests the E0, ED, F0 and F4 second-byte restrictions. Lean checks
the resulting theorem for all current and previous words whose previous
final byte is at most F4. This includes the all-zero history at stream
entry. An earlier invalid lead would already have failed its own block.

To regenerate the Core observation, run both Lean checks and replay LRAT
independently, use the same Core as the signed library. The output
directory is optional.

~~~sh
sh formal/native/utf8_core.sh "$CORE" --output "$work/block"
~~~

The [fixture](lanes.json) contains 86 Core assignments. The resulting
Lean theorem has 382 assignments, including the reference lanes. The
standalone fixture checks the full module digest and 13 malformed
inputs. For a semantic negative control on the pinned Core, change the
first right shift in the ASCII fast path from 40 to 56.

~~~sh
jq '(.fns[] | select(.name == {"module":"simdutf8","name":"utf8_block"})
    | .body[0].kind.Let.rv.Binary.rhs.Const.Int.value) = "56"' "$CORE" > "$work/short.core"
sh formal/native/utf8_core.sh "$work/short.core" --output "$work/short"
~~~

Lean rejects the change with current word 0 and previous word
4503599627370495. Changing that shift to 32 instead checks an extra
byte in the fast path. Lean and independent LRAT replay accept it.
