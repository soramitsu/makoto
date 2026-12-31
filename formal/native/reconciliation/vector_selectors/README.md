# Vector selectors and conversion loops

Run `sh formal/native/reconciliation/vector_selectors/test.sh` from the
repository root with `KAMOTSU` built from the same checkout. To reuse
a frozen executable pass its path as the sole argument.

* `issue bindings.json` emits one array of unsigned candidate words per
  decoder. The candidate fixture covers the eight insert arms, transfers,
  indexed operations, shifts and scalar rounding.
* `select routes.json sites.json definitions.json` compares Sail and C
  dispatch observations, compiles field tests, and checks target fanout.
  It resolves the first matching arm of each word, including the
  zero-immh retry at 339. The output contains word/tag pairs in insertion
  order followed by site records ordered by tag.
* `bind instrs64.sail loops.json priorities.json` checks the three source
  definitions, the entire generated conversion loops and alias priority.
  All uses of a temporary must agree and separate roles require distinct
  names. Each record contains the source hash, C hash and 37 role bindings.
* `coverage bindings.json accepted.json COUNT` checks the accepted
  word and tag pairs against all non-shadowed decoders, executors and
  insert arms. The report counts reached calls, operand positions and
  extensions for the supplied selector count.

The fixtures use an artificial dispatch of 561 clauses and 174 targets.
Tags 84, 85 and 406 have the same high selector bits as 83. The first
299 tags leave three free bits at offset 10 and the others leave two.
After removing aliases this gives 297 groups of eight and 261 groups of
four words. The binding fixture numbers its scratch variables afresh.
The regression hashes come from the previous independent implementation.
Fixture bodies are data and are never executed.

The [packet reader](../integrated_float_trials.py) authenticates the Arm
tree and execution-formals archive before passing observations to Makoto.
The independent Sail and C readers still supply the dispatch clauses.
The standalone regression exercises the comparisons and their failure
paths. The [full trial](../concrete-vector.md) also needs matching
hardware, linked observers and proof logs.
