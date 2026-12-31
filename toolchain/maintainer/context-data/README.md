# Replaying contextual arithmetic evidence

Run `sh toolchain/context-data-test.sh target/toolchain/makoto-seed` from the repository root. The fixture preserves the exact canonical Ukehi statement and certificate for `number::number_read#s24.overflow.1` from the compiler with Ofuda pin `79061c4ae5c489651c257c81e9a04e58007df86e5b0068b2ea79976a5a784144`. Both files omit the trailing line feed.

The test checks the statement identity, both counterexample branches and the digest of every regenerated signed cell. The matrices contain 55 and 38 rows of 26 columns each, including zero columns. The test mutates all 93 weights one at a time, checks a valid positive multiple and rejects truncated, reordered and noncanonical certificates. It checks changed statements both against the original identity and against the inner replay rule. Separate controls distinguish a vector's explicit capacity from its length and exercise guarded updates to the proof context.

## Scope

`makoto-derive replay-context OFUDA PIN ARTIFACT EVIDENCE_DIR PACKAGE` performs the checks of `replay-focused` and explicitly enables `makoto-context-data/1`. The additional interpretation applies only to unprepared `makoto-linear/4` contextual and focused envelopes. Existing closed and countdown rules have priority. Every statement must still be regenerated from the authenticated source and proved independently.

Contextual translation keeps the full premise order. It instantiates recognized universal premises with both guards, simplifies from earlier positive facts and introduces fresh integers for quotients, reads and conditional values. A counterexample extends to those fresh variables by choosing their actual values. A second quotient pass handles terms exposed by reads. The focused singleton rule retains the focused premise selection described in [focused arithmetic](../focused-data/README.md).

A conclusion reduced to True by the ordered rewrites yields a constant contradiction. Only such a conclusion can enter a one-column matrix in these extra rules. Other conclusions require a complete supported lowering. An unsupported whole premise may be omitted, which strengthens the obligation. The graph determines the rows and branch order before the weights are applied. The unchanged arithmetic kernel checks every branch. Invalid weights on a recognized graph fail the command.

Unsupported projections, exhausted resource budgets and other decoded envelopes receive no additional replay count. The command reports how many envelopes only decoded. This replay does not establish correctness of the native code generator.
