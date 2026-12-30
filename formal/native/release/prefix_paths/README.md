# Linked prefix decoder

Run the fixture with a Kamotsu built from this checkout. Enable the Lean
step with the repository Lean toolchain on PATH.

    PREFIX_CHECK_LEAN=1 sh formal/native/release/prefix_paths/test.sh

The 134 words in `prefix.hex` and the two tail calls in `wrappers.json`
come from the linked 2,810-obligation Norito source built with Makoto
revision 3c40b9a8. The [container driver](../container_entries/README.md)
obtains live words and the Core binding for the two tail calls.
The [signed reader](../string_results.sh) checks the fixed and compact
decoder against the archived proof inputs.

* `audit` projects the fixed-width load expression, checks the result
  and stack bytes on four return paths, and executes all 2,560 compact
  digit cases. It compares them with the expected decoder transitions.
* `signed` produces the same action and instruction offsets. It adds
  the [axiom check](../../core_axioms.lean.inc) for the fixed-width
  theorem, which must use exactly one reflected bit-vector proof.
* `flow` rebuilds every successor, checks all eight combinations of the
  three entry guards and verifies the four byte-index comparisons. It
  requires the resulting 110 reachable words to match the lift.
* `container` supplies the digit table and arithmetic lemmas to the
  existing length-reader proof. `wrappers` checks the signed binding
  and both public tail calls.
* `controls` reruns the lift and control-flow checks on 13 named edits.

The fixture compares complete projections with the original Python tools.
It flips one bit at each word separately for each of the three checks.
Of 134 edits, the image and container lifts each rejected 94 and changed
12 projections. The flow check rejected 21 and changed three. A changed
projection still needs its Lean proof. The standalone run checks the
original fixed value, reachability and digit lemmas and rejects a changed
cursor expression.

For the full string proof, follow the [archive instructions](../../README.md)
with matching signed inputs. That run also checks the compiled dependencies
and replays the fixed-width solver evidence.
