# Replaying grounded arithmetic evidence

Run `sh toolchain/context-data-test.sh target/toolchain/makoto-seed` in the repository root. The fixture preserves the exact Ukehi statement and certificate for `lex::lex_suffix#s85.overflow.1` in the compiler with Ofuda pin `3304fe149f59de37abbad6d9ad4de8fb78b378c3eb5de9dc956022b1f89af31f`. Neither file ends with a line feed.

The regression checks the statement identity and both production matrices, with 16 and 17 rows of 15 signed columns each. It checks the digest of all 495 regenerated cells and changes the 33 multipliers individually. Additional tests cover a false antecedent, an unknown Boolean, inconsistent assignments, a repeated list's out-of-range default, malformed weights and a changed conclusion. The source tests in `derive-test.sh` regenerate two claims from a recursive function and rebind every digest after changing the body, claim or weights.

## Scope

`makoto-derive replay-grounded OFUDA PIN ARTIFACT EVIDENCE_DIR PACKAGE` performs the checks of `replay-context` and enables `makoto-grounded-data/1` for unprepared `makoto-linear/4` grounded envelopes. All statements must still be regenerated from authenticated source and established independently.

Propagation starts from the original positive hypotheses. The checker learns exact scalar values and closed integer repetitions from typed equalities. It can use a consequent only after proving its antecedent and a disjunction's remaining arm only after ruling out the other arm. A branch outside an integer repetition reads zero. Each learned value holds in every counterexample to the original statement. Substitution therefore preserves any counterexample. The pass must learn at least one value and reach a fixed point within eight passes.

The focused translation builds the ordered arithmetic graph after these substitutions. The unchanged arithmetic kernel checks every branch against the certificate. An invalid multiplier on a recognized graph fails replay. Unsupported forms, exhausted resource bounds and unsupported preparation receive no additional replay count. The command reports any envelopes it only decoded. This check does not establish correctness of native code generation.
