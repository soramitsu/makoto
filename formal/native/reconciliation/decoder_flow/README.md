# Decoder control flow

The [archive host](../operand_proofs.sh) supplies normalized C
statements and the lexical paths of [events](../inner_events/README.md).
Makoto resolves forward jumps, switch labels and if/else exits from
the physical statements. It compares incoming reachability with the
lexical paths intersected with the active executions, then checks the
ordinary and pending returns. Branches at distinct statement positions
remain independent. Each graph records its event rows and the digest
of the ordered decision diagram, including the two terminal IDs.

The `tables` command exercises [std::bdd](../../../../std/bdd.spec.mkt)
against all 256 Boolean functions of three variables and their 65,536
ordered pairs. `batch` checks individual decoders, parent event rows,
and the six edge and predicate controls on the ABS switch. `audit`
requires those controls and checks the pinned coverage totals.
`graph` exposes just the graph check for a standalone observation.

Run the following from the repository root with a matching checkout
build of Kamotsu and makotoc.

~~~sh
sh formal/native/reconciliation/decoder_flow/test.sh
FLOW_SCALE=1 sh formal/native/reconciliation/decoder_flow/test.sh
~~~

The first command checks 12 graphs, the six controls, 31 additional
edits and incomplete coverage. The second also compares a synthetic
3,909-decoder population containing 894,259 statements, 39,457
branches, 52,995 jumps and 18,716 event sites against its reference
digest. These fixtures exercise the reader. For the pinned release use
the [inner replay](../inner-paths.md#reproduction) through
`check_inner flow`. This calls `operand_proofs.sh --run-flow` and
checks [InnerFlow.lean](../InnerFlow.lean) and three false statements.
