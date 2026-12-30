# Scalar argument forms

Run these commands from the repository root with Kamotsu built from
this checkout, jq and shasum. The second run also uses Lean 4.30.0
and leanchecker. Pass a checker binary as the only argument to reuse it.

```sh
sh formal/native/reconciliation/scalar_forms/test.sh
SCALAR_CHECK_LEAN=1 sh formal/native/reconciliation/scalar_forms/test.sh
```

[The packet driver](../operand_proofs.py) uses `--run-scalar` with
[the execution-site paths](../execution-sites.md). The driver obtains
the Sail and C syntax from the pinned input readers, checks
[the scalar bindings](../scalar_bindings/README.md), invokes the
renderer and replays the generated Lean proofs.

* `expand` substitutes fields, constants and locals. [The resolver](src/resolve.mkt)
  preserves the order of writes and rejects unresolved names, unmatched
  locals and changes in selector length.
* `catalog` runs that resolver and [indexes the results](src/main.mkt)
  by decoder, call and position. Only the recorded zero and false
  choices are allowed. An immediate prerequisite applies to the whole
  expression. Two incompatible prerequisites invalidate that expression.
  The result begins with a JSON line containing statistics, tables and
  guard requests. The complete Lean source follows.
* `render` [generates the typed Lean expressions](src/render.mkt)
  directly from the table of forms. Lean checks the widths and ranges,
  including positive denominators and the upper bound for shifts.
* `guard` and `helpers` [read the throwing paths and scalar functions](src/guards.mkt)
  against [the recorded definitions](guards.json). They return the
  expected and actual C fragments, including the changes used for
  rejection tests. The packet driver passes these pairs to the
  independent [compiler token checker](../compiler_views/README.md).

[The controlled population](corpus.jq) has 2,666 positions, 1,875 calls,
1,261 decoders, 576 selectors and 40 guard sites. It exercises all 201
forms, including 1,154 selector reads at 1,035 positions. The test compares
the complete JSON and Lean output with digests from the independent reader
and rejects [46 changed inputs](edits.txt). The branch and helper tests
compare the fragments sent to the token matcher and reject 15 changes.
The optional Lean run checks 66 declarations across the six modules.
Only the packet replay establishes correspondence to the supplied archive.
