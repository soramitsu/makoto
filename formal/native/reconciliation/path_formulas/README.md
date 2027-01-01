# Scalar path formulas

Run `sh formal/native/reconciliation/path_formulas/test.sh` with
`KAMOTSU` pointing to a compiler built from this checkout. Pass a built
`path_formulas` executable as the first argument to test that exact binary.
No solver or retained machine image is needed for the fixtures.

The [symbolic CPU](../batch_paths/README.md) exports unsimplified Z3 syntax
in postorder. A node records an operator, width and references to earlier
nodes. Width zero means Boolean. Literals list their bits from least to
most significant. Extract appends its high and low positions, and zero
extension appends its extra width. Each input node denotes a fresh symbol.
The reader accepts widths up to 4,096 and at most 32 MiB of graph data.

* `expression FILE` takes `[nodes]` and asserts the final Boolean node.
* `path FILE` takes `[nodes,conditions,claims]` and asserts all the
  conditions and the negation of the conjunction of the claims. Each
  condition or claim is an index into the same node list.
* `inventory BODY RECORDS` takes the linked ARM64 bytes plus
  `[visited,records]`. The sorted instruction indices must cover the
  body. Each record has a start cut, path number, end cut (or −1 for
  return), formula digest and proof digest. The reader checks the cuts,
  contiguous numbering from every head and the coverage before emitting
  the report.

The [standard circuit builder](../../../../std/cnf_builder.spec.mkt)
keeps signed literals, shares exact commutative gates and prints clauses
in creation order. Generation and replay both reconstruct these bytes.
The [proof reader](../path_evidence.sh) checks each LRAT proof against
that exact input. The CPU lift, serialization, translation and connection
to the Lean path hypotheses remain trusted.

The four fixtures pin DIMACS digests computed by the independent
Python circuit implementation that `symbolic_circuit` replaced. The first two
exercise all supported operators at four bits and an unsplit path at
129 bits. The other two contain the fast-row expressions obtained from
the compiled adaptive and residual Core. The script also checks eight
modeled path records and rejects 23 changes. These checks exercise the
encoding. See the [archive commands](../README.md#adaptive-and-valid-first)
for a particular linked body and its certificates.
