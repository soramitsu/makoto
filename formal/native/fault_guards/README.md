# Checked fault selection

[verify.sh](../faults/verify.sh) runs this package on the original Core,
the [linked observations](../fault_blocks/README.md) and a packed copy of
the corresponding instructions. Run `sh formal/native/fault_guards/test.sh`
for a portable check with a Kamotsu carrying this checkout's standard
library. Run the full driver to check the generated Lean statements.

* [Source shapes](src/shapes.mkt) retain parameter modes, local types,
  result types, statement order, site IDs and operands. Spans and erased
  proof annotations are excluded. One hash retains numeric callees.
  The other resolves each Core call ID to its fully qualified name.
* [Selection](src/selection.mkt) checks the [nine selections](selection.json).
  The header proof only covers a prefix. It matches the ABI, five
  initial assignments and six writes directly. The UTF-8 chunk and
  tail cases start from different states.
* [Entry](src/entry.mkt) checks 25 reviewed source fingerprints and
  [ten entry paths](entries.json). For the closed map fixture it
  compares the literal loaded from the image with the six Core bytes.
* [Local operands](src/operands.mkt) checks [27 arithmetic, 18 bounds
  and ten immediate cases](local.json). [Live values](src/live.mkt)
  checks [15 further register and branch cases](live.json). An incoming
  branch that bypasses a required operand definition invalidates the case.

Each row carries a Lean fragment and its corresponding report fields.
The [templates](templates) define the statements instantiated from the
observed code. The independently maintained [Lean models](../faults/)
and the separate [window generator](../diagnostics/) remain part of the
check. Several proofs cover the same diagnostic. Count distinct block
addresses in their strongest verified scope.
