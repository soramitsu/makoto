# Decoder operand atoms

This package maps observed Sail expressions and generated C assignments to
the typed slots used by [ExecutionOperands.lean](../ExecutionOperands.lean).
It checks the provenance of each supported value, preserves the order of
arguments and emits one Lean definition per distinct slot. An unsupported
expression remains an `other` slot. A missing or inconsistent producer of
a recognized form causes failure.

Run with Kamotsu from this checkout and `jq`, `gzip`, `sed` and `shasum`
on the path. The script uses a temporary package.

```sh
sh formal/native/reconciliation/operand_atoms/test.sh
```

Pass the path to an already built checker as the only argument to test
that artifact. Set `OPERAND_LEAN_BIN` to the directory containing Lean
4.30.0 and leanchecker to rebuild and recheck both modules. To check the
runtime, point `OPERAND_RUNTIME` to a directory containing Sail 0.19's
`sail.c`, `sail.h` and the Arm v9.4-A `prelude.sail`. The
[packet audit](../execution-operands.md) extracts them directly from
the release and manifest and runs the source and proof controls.

## Checker interface

Each JSON input is a separate file. The checker writes the result to
standard output and exits with status 1 on rejection.

- `classify INPUT` reads a batch of decoder observations. Each observation
  is `[fields, locals, enums, calls]`. The field map gives the first bit
  and width. Each local records declarations, scratch initializations
  and ordered writes. A write gives its line, operation, operands, optional
  conditional statement and the producer tree for a bit selection or join.
  Each call pairs its line with argument records containing source spelling,
  C spelling, ABI class, C type, source expression and binding history.
  The result preserves decoder, call and argument order including unit
  calls. `path INPUT` traces numeric conversions back to their bit producers
  for the mutation checks.
- `inventory GROUPS` accepts the ordered triples
  `[decoder, argument_classes_by_call, atoms_by_call]`. It checks totals,
  reports the open classes and assigns shape numbers on first occurrence.
  `sample GROUPS` omits the full-corpus totals for small tests.
- `rows ROWS ExecutionRows.lean.in` takes the inventory's `rows` and prints
  the Lean source with the 73 groups and their completeness proofs.
- `runtime SAIL_C SAIL_H PRELUDE` checks input hashes, carrier spellings,
  nine C helpers and the signed and unsigned Sail external maps.

## Regression data

`observations.json` contains minimized observations for all 18 outcomes.
The original classifier and conversion reader supplied the expected
answers. The tests also edit the observations to change signs, widths,
producer order, initialization, selection, guards and constants.

`groups.json.gz` contains the full ordered class and slot projection from
a reconstructed C fixture. The indices, counts, generated Lean and kernel
reports are compared with outputs from the independent pre-port reader.
This fixture has different local and anonymous argument counts from the
qualified C release. The regression checks the translation. Only the full
packet audit checks the actual decoder sources, the original compiler
output hash and the published report hash.
