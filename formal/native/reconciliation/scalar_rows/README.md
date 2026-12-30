# Scalar projection to Lean

The [Makoto renderer](src/main.mkt) receives an ordered array of triples.
Each contains the target name, parameter descriptions and the common
normalized program from [the scalar check](../scalar_selection/README.md). The
target order fixes the ordinals in the executable tests. The renderer
checks operation arities, maps each supported source constant to its
ordinal and restricts generated helper names to the constructors of
[Helper](../ConcreteScalarEval.lean). It refuses invalid flags, negative
slot indices and loops with a nonzero lower bound or a step other than
one. It limits input to 16 MiB, output to 64 MiB and each nesting depth
to 256. A rejected projection produces no partial Lean text.

Use Kamotsu built from this checkout. The portable test checks both
emitted files against digests from the former Python renderer, then
checks 15 malformed inputs. To compile the fixtures, run the second
command with the Lean 4.30.0 installation. It also checks both modules
with `leanchecker` and rejects a false table size.

```sh
d=formal/native/reconciliation
sh "$d/scalar_rows/test.sh"
LEAN_BIN="$leanbin" sh "$d/scalar_rows/test.sh"
```

The 21 synthetic targets in [all.json](fixtures/all.json) exercise all
28 constants, 27 helper constructors and the expression and statement
forms. Some calls are only syntax examples. The [execution subset](fixtures/live.json)
contains four programs for register transfers, flag updates and a loop.
The independent Python evaluator and the two executable Lean models
agreed on 768 generated frames for those programs during migration. An
edit to the destination flag changed the result.

For the 127 archived targets and the native C execution checks, follow
[the scalar reproduction steps](../concrete_scalar.md). The synthetic
fixtures leave that separate archive check open.
