# Bit-vector terms

This library builds the terms that the instruction audits used to build with z3py. A `Terms` value stores each distinct term once. `graph` prints the same document as `formula_graph` in `adaptive_proof.py`, which is the input of [`symbolic_circuit`](../symbolic_circuit).

- `solver_terms` has the constructors, substitution, evaluation of up to 128 bits, SMT-LIB text and graphs. `apply` checks the operand widths. Comparisons are not reordered. z3py puts a literal right operand of `==`, `!=` or an order relation first, so a caller that needs the same graph must do that itself.
- `solver_text::read_term` reads one SMT-LIB term, including `let` and the `(_ repeat n)`, `(_ extract h l)` and extension operators.
- `solver_session` sends definitions to a running Z3. `simplify` returns the solver's own simplified term. `simplify_nested` keeps nested sums, where `simplify` would merge equal terms. `decide` checks a conjunction with the `qfbv` tactic in its own scope and returns 0 for unsatisfiable, 1 for satisfiable and 2 for unknown. An error or an unknown operator in a reply is a refusal.

A program that uses a session writes requests to its standard output and reads replies from its standard input. [`run.sh`](run.sh) connects both to the Z3 command line.

```sh
sh formal/native/reconciliation/solver_terms/run.sh "$Z3" PROGRAM ARGS...
```

The simplified form of a commutative term can list its operands in another order than `z3.simplify`, since the solver orders them by creation time. The [test program](../solver_cases) asks the solver to compare each expression with its simplified form.

The fixture of that program holds 89 random expressions of 0, 1, 8, 32, 64 and 128 bits. The expected graphs and values come from z3py 5.5.0. Set `MAKOTO_DRIVER` to the [self-hosted driver](../../toolchain.sh).

```sh
sh formal/native/reconciliation/solver_cases/test.sh "$Z3"
```
