# Closing the execution argument programs

Run `sh formal/native/reconciliation/operand_catalog/test.sh` from the
repository root with `jq`, `shasum` and a Kamotsu built from this checkout.
A single optional argument selects an existing checker binary. The archive
command is [documented with the execution sites](../execution-sites.md).

The [driver](../operand_proofs.sh) reads pinned scalar, write and helper
archives and calls `operand_catalog complete`. The input contains the
family records, parent slot tables, calls, dimension bindings and formal
execution sites. The checker also takes the parent Lean row file and
[the proof template](OperandCorpus.lean.in). It performs these checks
before writing the JSON tables and generated source.

* [Reconstruct the 312 primary identifiers](src/base.mkt) from 4,651
  parent rows. The fallback slot must have a unique spelling.
* [Assign each open coordinate](src/rules.mkt) to one of the three
  families. Match 2,666 scalar, 2,810 guarded write and 372 helper
  positions. Preserve the 102 nondeterministic choices and exercise
  nine changed inputs.
* [Combine the rules](src/compose.mkt) with 195 dimensions, matching
  74,449 positions in 11,235 calls. The lookup key is the decoder,
  call ordinal and position within that call. Reject repeated keys.
* [Check the reads](src/reads.mkt) against the selectors with their
  multiplicities and [emit the source](src/emit.mkt) in program order.

The portable tests use two controlled populations. [The first](corpus.jq)
tests parent rows, 1,154 selector uses and the complete 4,817-program
source writer, including 34 corruptions. [The second](plan.jq) checks
composition across all calls and slots with deliberately shared program
shapes and 22 changed inputs. The tests pin the bytes of the earlier
independent generator. They do not run Lean or authenticate the archive.
