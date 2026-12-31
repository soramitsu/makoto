# Symbolic execution of instruction bodies

This package runs a Sail instruction body and its generated C function on
the same decoded arguments, with symbolic registers and memory, and compares
every branch and call. It gives the observations of the retired
`execute_bodies.py`, `memory_single.py` and `memory_sources.py` and collects the shared solver
nodes for the [effect reader](../effect_terms/src/main.mkt).

```sh
sh run.sh EXECUTABLE MODE JOBS [ROUTINES]
```

| Mode | Input | Output |
| --- | --- | --- |
| `states` | rows of tag, arguments, `[SAIL,C]`, a flag for the ordinary comparison and feature profiles | Z3's version, then calls, guards and shared nodes of every path, or the refusal |
| `effects` | `[[[TAG,[SAIL,C]],...],REQUESTS]` | report by routine, number of requests and paths, calls, and the nodes |
| `traces` | rows of tag, arguments and C | the choices and fetched statements of every path of the C body, and `null` or the refusal |
| `expressions` | terms in prefix form | the same trees as in `states` |
| `projections` | `[[TAG,[SAIL,C],[ARGUMENTS,...],COORDINATED],...]` | for each request the Lean program, its paths and its calls, or the refusal |
| `partitions` | `[HELPERS,[[EDIT,[TRANSFER,...]],...]]` | for each transfer its inner calls, `null` for an alignment abort, or the refusal |
| `profiles` | `[HELPERS,[EDIT,...],CONTROLS]` | an empty text for each accepted alignment profile, or the refusal |
| `definitions` | `[[NAME,[SAIL,C]],...]` | the parsed helpers for [memory_helpers](../memory_helpers/README.md) |

A tag counts from one in ROUTINES, by default
[targets.json](../decode_programs/targets.json). `states-nofold`,
`traces-nofold` and `effects-nofold` assign zero in `undefined_int`, as the unfolded emulator
does. `effects` stops at the first refusal and needs every routine.

`traces` serves the [scratch audit](../body-scratch.md). A path that reads a
value without a definition also lists what it had fetched, with `null` for
its choices. The last four modes serve the [memory audit](../memory-calls.md) and take
compact JSON. HELPERS has a member `NAME:[SAIL,C]` for each routine that a
transfer reaches. EDIT is `null` or `[NAME,C,TEXT]`, the new text of one
side. A TRANSFER has the side, the direction, the size, SIMD, joint pair,
the residue, LSE2, DEVPAGE2, LRCPC3 and enforced alignment. CONTROLS is the
member `initial` in the report of [sail_packets](../sail_packets/README.md)
`controls`. The profile holds only at EL0 of AArch64 outside streaming mode with
the fixed HCR_EL2, SCR_EL3 and SCTLR_EL1 of the retail run. A coordinated
request must pass the ordinary comparison before its projection starts.

[run.sh](run.sh) connects the program to one Z3 process through two named
pipes. Set `Z3` to choose the solver.

* [`std::sail_syntax`](../../../../std/sail_syntax.spec.mkt) reads both bodies.
* [terms.mkt](src/terms.mkt) builds each term once and follows the coercions
  of z3py, including the order of its operands.
* [solver.mkt](src/solver.mkt) writes SMT-LIB and reads simplified terms.
* [execution.mkt](src/execution.mkt) interprets the statements and the
  permitted helpers. An unknown helper is refused.
* [helpers.mkt](src/helpers.mkt) reads the memory helpers. A refused text
  matters only when a transfer reaches it.
* [cases.mkt](src/cases.mkt) and [parts.mkt](src/parts.mkt) follow one
  transfer down to its numbered single accesses and check the alignment
  profile. [paths.mkt](src/paths.mkt) turns the calls of a memory
  instruction into a Lean program.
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

The test takes the paths of this executable and of `sail_packets` as
optional arguments. It reads the controls that `sail_packets` writes and
refuses each changed one. The bodies in
[jobs.json](fixtures/jobs.json), [traces.json](fixtures/traces.json) and
[memory.json](fixtures/memory.json) are synthetic. The other fixtures are the answers of the Python evaluators, with
sorts and operators renumbered.
