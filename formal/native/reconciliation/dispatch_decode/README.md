# Generated dispatch reader

Run from the repository root with Kamotsu built from this checkout and
`jq` on the path.

```sh
sh formal/native/reconciliation/dispatch_decode/test.sh
```

The script builds a temporary package using `KAMOTSU` or `kamotsu`.
Pass an existing checker as its first argument to reuse it. The synthetic
[C example](sample.c) exercises two selector routes, an empty group,
a nested guard, invalid operand bits and both exception paths.
[The expected rows and spans](expected.json) were recorded by the prior
C reader. The test also rejects 30 changes to the model and six edits
to individual definitions. Changing a legal exception bit changes the
observation that reaches the table comparison.

## What the commands read

* `unit GROUP FILE` reads one complete C definition for the named group
  and returns a JSON array of rows, the miss location or null, the tags
  followed by exception checks, and the scratch names in declaration
  order. The [token reader](src/reader.mkt) checks labels, local names,
  PC and opcode copies, short-circuit conditions, signed SEE tests and
  writes, argument order, cleanup and exception propagation. Selectors
  have ordered route tests and callees instead of clause rows.
* `model FILE` indexes all definitions and reads every dispatch function
  in emission order. [The scope check](src/scope.mkt) requires every
  clause target to be present. It checks the order and counts of scratch
  references in the body, the surrounding declaration and cleanup region,
  and the complete file. Each group maps to the single-definition result,
  the function bounds and the surrounding region bounds. All offsets are
  bytes and each upper bound is exclusive.

The C reader retains mask shifts and opcode shifts. The
[comparison](../dispatch_tables/README.md) converts those fields and
compares against the [independent Sail reader](../dispatch_clauses/README.md).
The [packet host](../dispatch_audit.sh) authenticates the model and
uses [the lifetime checks](../helper_bindings/README.md) for static
declarations, exact startup and finish bodies and direct model hooks.
It checks that both readers identify the same region bytes.

These commands read a restricted C emission grammar. The standalone
test does not authenticate an Arm model or establish the behavior of a
handler. See [the dispatch audit](../dispatch.md) for the complete
packet, recording trials and Lean checks.
