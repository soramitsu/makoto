# Branch statements and Lean programs

Run `sh formal/native/reconciliation/branch_programs/test.sh` with jq
and a matching Kamotsu, or pass a built checker as the first argument.
The fixture compares both translations, the standalone renderer and the
complete witness with digests from the previous implementation. Its small
trees exercise the transport. They do not assert the branch semantics.

The [projection](../regenerated_projection.py) supplies the parsed
parameters and flattened steps. The [translator](src/statements.mkt)
checks every local, scratch reference and forward edge. A declaration
introduces a new slot. A Sail binding can refer only to earlier slots on
its right side. Recreating a C scratch cell binds it before the reference
is read. The returned instruction lists preserve input order.

* `sail TREES` and `c TREES` read a JSON pair of `[parameters, steps]`
  records, first BranchTo and then BranchNotTaken.
* `fall TREE` reads the second Sail record alone for the parser controls.
* `render PAIR` checks two lists of instruction strings, each containing
  1 to 200 rows with at most 1,024 bytes per row.
* `witness PROGRAMS` takes both pairs in Sail and C order. It writes a
  [Lean module](src/witness.mkt) with two coverage theorems and eight
  altered programs. Every change must affect its intended instruction.

The [Lean interpreter](../BranchProgram.lean) independently checks the
effect order for six branch kinds and the fall-through case. Its
[qualification](../regenerated-sail.md) still depends on the original
provenance checks, upstream parsing and the bounds of the symbolic model.
