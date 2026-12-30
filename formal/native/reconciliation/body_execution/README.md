# Symbolic execution of instruction bodies

This package runs a Sail instruction body and its generated C function on
the same decoded arguments, with symbolic registers and memory, and compares
every branch and call. It answers the observation commands of
`execute_bodies.py` and collects the shared solver nodes for the
[effect reader](../effect_terms/src/main.mkt).

```sh
sh run.sh EXECUTABLE MODE JOBS [ROUTINES]
```

| Mode | Input | Output |
| --- | --- | --- |
| `states` | rows of tag, arguments, `[SAIL,C]`, a flag for the ordinary comparison and feature profiles | Z3's version, then calls, guards and shared nodes of every path, or the refusal |
| `effects` | `[[[TAG,[SAIL,C]],...],REQUESTS]` | report by routine, number of requests and paths, calls, and the nodes |
| `expressions` | terms in prefix form | the same trees as in `states` |

A tag counts from one in ROUTINES, by default
[targets.json](../decode_programs/targets.json). `states-nofold` and
`effects-nofold` assign zero in `undefined_int`, as the unfolded emulator
does. `effects` stops at the first refusal and needs every routine.

[run.sh](run.sh) connects the program to one Z3 process through two named
pipes. Set `Z3` to choose the solver.

* [`std::sail_syntax`](../../../../std/sail_syntax.spec.mkt) reads both bodies.
* [terms.mkt](src/terms.mkt) builds each term once and follows the coercions
  of z3py, including the order of its operands.
* [solver.mkt](src/solver.mkt) writes SMT-LIB and reads simplified terms.
* [execution.mkt](src/execution.mkt) interprets the statements and the
  permitted helpers. An unknown helper is refused.
* [pairing.mkt](src/pairing.mkt) splits the paths and compares two sides.

Two terms are accepted as equal only if Z3 reports that their difference is
unsatisfiable within five seconds. A timeout is a refusal. Sorts and
operators are numbered by their first use in a path. Z3py's own
numbers differed from run to run. A refusal that quotes a composite term
prints it in prefix form.

## Check

From the checkout, with jq, Z3 5.5.0 and a Kamotsu built from it, run

```sh
sh formal/native/reconciliation/body_execution/test.sh
```

The test takes an optional executable path. The bodies in
[jobs.json](fixtures/jobs.json) are synthetic. The other fixtures are the
answers of the Python evaluator, with sorts and operators renumbered.
