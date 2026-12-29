# Evaluating helper replies

The [Makoto checker](src/main.mkt) runs the Sail and generated C helper
bodies separately. It follows branches, explicit jumps, memory writes to
result pointers and handled exceptions. The two programs must agree on
the projected replies. For a constrained choice the C result must be
the checked default, and every source choice is tested separately.

The [configuration](programs.json) names the helper definitions, request
tags and the eight primitive mutations. The host uses the shared
[helper parser](../execution_helpers_paths.py) on the adapted definitions.
The checker rejects collisions with its reserved adapter names.

* `prepare` converts the tuple and register spellings used by these
  definitions into the shared grammar.
* `banks` evaluates 128 shift pairs, five constrained requests, four
  rounding modes, 18 FP constants and 768 VFP expansions. Register
  values use [partial words](../../../../std/partial_bits.mkt) with explicit
  widths. A numeric result that needs an unresolved bit is rejected.
* `masks` checks 32,768 inputs against an independent arithmetic result.
  It distinguishes 23,360 returned pairs, 1,216 undefined exits and
  8,192 failed assertions. The ordered transcript records the low
  rotation bits and accounts for all assignments of the high bits.
* `mutations` and `probe` require success on the original programs and
  failure after each specified edit.

Run the synthetic paired programs and rejection checks from the repository
root with a matching compiler and package manager on PATH.

```sh
sh formal/native/reconciliation/reply_tables/test.sh
```

The [reply rows](../reply_rows/README.md) bind those results to the
argument traces. See [the proof boundary](../execution-replies.md) for
the full packet commands and remaining assumptions.
