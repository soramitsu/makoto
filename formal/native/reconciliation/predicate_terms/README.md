# Resolving decoder predicates

The [reader](src/main.mkt) follows the writes visible at each Sail and C
read site. A source test and a C test must agree on both operands and
branch direction. The reader retains the original positions when
expanding local bindings, including earlier assignments to a shadowed
constraint reply. It checks widths for slices, concatenations and erased
final cases. For a missing final case it enumerates the scrutinee and
requires the preceding tests together with that case to cover every
value.

The [packet runner](../operand_proofs.sh) supplies the lexical facts from
[the source and C scanners](../decoder_syntax/README.md). The reader
uses one JSON record per line for the following commands.

* `compiled` resolves the specified C reads in a record of the form
  `[label,flow,reads]`. The [observation audit](../observations/README.md)
  uses this for the MOPS register tests. `trees` accepts the same record
  and follows the writes to each named selector.
* `aligned` returns the common tests with their polarity and two read
  locations, the records of removed tests and any assertion predicate.
* `projection` resolves those tests to fields, constants, tags and
  replies. The [ordered path checker](../decoder_paths/README.md) uses
  the result for assertions, early returns, setters and call gates.
* `arguments` compares each pair of helper arguments at the two call
  positions and returns their shared expressions for the
  [request audit](../request_sites/README.md).
* `writes` pairs the source and generated writes that feed each
  [execution argument or local selector](../execution-writes.md). It
  follows copies back to the contributing stores, compares their order
  and guards, and reads each right hand side before the store. It also
  checks [length selectors](../length_selectors/README.md). A shadowed
  halfword must be used inside its own case. A later write to an element
  size cannot supply an earlier read. `histories` adds the source and
  C expression trees used by the operand archive. In the source tree
  identifiers have their Sail spelling, including any literal `z`.

A flow contains widths, writes by variable, branch histories and C
statements. Each write history preserves the statements, scratch
initializations and declarations. The paired commands take a record
`[flow,fields,bindings,initialTypes,sourceHistories,items]`. The items
are paired events for `aligned` and `projection`. Use
`[SailArguments,CArguments,SailLine,CLine]` for `arguments` and a list of
`[SailName,CVariable,SailCallLine,CCallLine,Parameter]` for `writes` and
`histories`. The
parameter is the ABI signature entry or null for a local. Supply the
enum tag map as a second file to `projection`, `arguments` and `writes`,
plus `histories`. The standalone `terms` command accepts a single JSON
array of Sail predicates. `coverage` checks a single list of patterns
with the same exhaustive test used for erased final cases.

Run the fixture from the repository root with jq and a checkout build
of Kamotsu.

```sh
sh formal/native/reconciliation/predicate_terms/test.sh
```

The fixture compares complete terms and checks 32 rejected inputs.
It covers the distinction between a five-write integer local and a
Boolean switch, getter provenance, branch polarity, assignment order
and exhaustive case erasure. For the repaired model use the
[packet replay](../inner-paths.md) through `paths`, `observe` and
`requests`. The Lean proof also depends on the lexical inputs and the
separate control-flow and source feature checks.

For differential testing the earlier `f7e11ae` source and `d65d3d27`
C model supplied all 3,909 decoder pairs. The temporary inputs used the
[selector fixture adjustments](../length_selectors/README.md). For the
write projection only, 166 direct positions used an older
`undefined_range` initializer. In those fixtures the comparison used
the checked zero lower bound in place of the older call. The two
readers agreed on all 9,842 direct alternatives, 576 local histories,
68 reads before a later write, 274 traces and the generated Lean table.
The repaired model and its packet digests still require the pinned
[write audit](../execution-writes.md#reproduction).
