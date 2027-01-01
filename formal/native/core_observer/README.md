# Core and ARM64 observations

Evaluate a Core function and its linked instructions separately, and
print the resulting terms. Both evaluators come from the
[shared model](../core_model/). The callers write every goal and check
its proof.

    sh formal/native/core_observe.sh terms "$image" "$core" "$ids"
    bash formal/native/core_verify.sh --core "$core" --object "$image" \
        --output "$out" --only payload::fits

The [adapter](../core_observe.sh) selects routines by their retained entry
address and passes the reports on. `terms` serves the portable goals,
`frame` the header and word stores, `scalars` the progress and slot
proofs, `code` the changed instructions of a mutation control and
`initializer` the encoder's 40-byte result. `core_observer block` gives
the Core terms of `simdutf8::utf8_block`. A path that the evaluator does
not model is reported or ends the command with a reason. Status 1
without a report means that the input is refused.

The [verifier](../core_verify.sh) proves that the linked entries of the
[catalog](../core_entries.json) return what Core returns and write what
Core writes. [core_equivalence](../core_equivalence/) states each theorem.
Lean, leanchecker and the [RUP reader](../rup_check/) decide. A report is
published after all selected entries pass. `--replay` regenerates the
goals and checks the retained refutations without a search.

`sh formal/native/core_observer/test.sh` compares 69 reports and 18
refusals with those of the previous Python interpreters on twelve
routines. `sh formal/native/core_observer/verify.sh` proves and replays
four of them, and refuses a changed instruction, a renamed function,
another image's archive and an empty refutation. The second test needs
Lean 4.30.
