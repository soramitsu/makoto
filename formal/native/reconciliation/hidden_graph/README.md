# Generated C dependency graph

Run `sh formal/native/reconciliation/hidden_graph/test.sh` with the
Kamotsu from this checkout. The optional first argument is a previously
built executable. The tests use synthetic graphs, register names,
instruction sites and Sail responses.

[vector_hidden.py](../vector_hidden.py) scans the generated C, indexes
identifiers, and tokenizes decoder clauses. [guards.mkt](src/guards.mkt)
derives necessary literal bits from those tokens. [network.mkt](src/network.mkt)
computes both closures, assigns class-specific function IDs and packs
the edge and reader lists. It cuts calls only at the ISA and decoder
dispatch sites. The graph commands read JSON arrays with these columns
in order.

1. The lexically sorted function names and the register count
2. Call pairs and function-to-register pairs using zero-based indices
3. Root and selected decoder indices
4. Retained register indices and the restricted and unrestricted
   function indices used for export

[lean.mkt](src/lean.mkt) checks the ordered register universe, sites and
support partitions and renders the two Lean modules. The archived module
digests remain pinned in the caller. The independent dispatch audit
reconstructs the partition from the generated source.

Run `python3.12 -OB formal/native/reconciliation/vector_hidden.py --controls`
in the ARM64 qualification environment to check extraction failures and
escaped references. With the [retained inputs](../grouped-arm64.md#register-storage-and-the-linked-model)
the command builds the C observer, checks a normal and halted first step,
and compares the ordinary caller with the TPIDR_EL0 trial. The synthetic
fixtures cannot establish the archived caller digest.
