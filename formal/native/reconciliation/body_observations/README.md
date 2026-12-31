# Requests between the instruction-body readers

[decode_bodies.sh](../decode_bodies.sh) reproduces the body and effect
modules of the [reached instructions](../decode-bodies.md) and runs their
controls. Each step is a native command. This package writes the input of
the next command from the answers of the previous ones, checks the
inventories in between and assembles the authenticated source bundles.

| Module | Purpose |
| --- | --- |
| [programs.mkt](src/programs.mkt) | definitions and trees of both sides, requests to [decode_programs](../decode_programs/src/main.mkt), [body_execution](../body_execution/README.md) and [effect_terms](../effect_terms/src/main.mkt), and the observation report |
| [bundles.mkt](src/bundles.mkt) | sites and tables of a trajectory, the body and effect bundles and their digests |
| [trials.mkt](src/trials.mkt) | changed definitions, their refusals and the synthetic reader controls |
| [memory.mkt](src/memory.mkt) | requests, comparisons, Lean modules and reports of the [memory audit](../memory-calls.md) |

[observe.sh](observe.sh) and [controls.sh](controls.sh) hold the functions
of the driver. They use its variables and private directory and cannot run
on their own. [memory_sources.sh](../memory_sources.sh) runs the
`memory-` commands for `memory_calls.sh` and `memory_controls.sh`. It checks
the alignment profile of the unedited helpers first, with `memory-profile`
and `memory-profiled`. `lists` checks the numbered routines and enumeration
members, so a driver calls it before any command that takes them.

A command prints its answer only after all checks have passed. A
refusal ends with status 1 and names the reason. If the input
does not have the expected shape, the reason is empty and the driver names
the command. `paths` and `probe` read zero in `undefined_int` only
with the suffix `-nofold`. Every call therefore selects its own scope.

## Check

From the checkout, with jq and a Kamotsu built from it, run

```sh
sh formal/native/reconciliation/body_observations/test.sh
```

[memory_source_tests.sh](../memory_source_tests.sh) runs `memory_sources.sh`
itself with these fixtures. It executes the alignment profile and stops
each mode with a change of both languages.
[decode_body_tests.sh](../decode_body_tests.sh) runs both control modes of
`decode_bodies.sh`. Its optional argument is a directory with the five
programs that they use.

A changed input counts as refused only if its reader ends with status 1 and
names a reason. A missing program, a signal, a silent failure, a text that
is cut short and a file that cannot be written are errors of the run and
stop the driver. So does a program that ends with status 0 and prints
nothing. Both driver tests cause these failures with `sh` and with `bash`
and silence each program in turn.

The test takes an optional executable path. The fixtures contain one
synthetic decoder, one synthetic routine and five words. The former Python
driver supplied the requests, the report, the refusals and
the edits. Its checks of the 971 sites and of the 15 effect patterns
were off, because this small inventory cannot meet them. The test covers
both on their own. The native execution reader supplied `effects.json` and
`outcomes.json`. For the memory steps, [memory.jq](memory.jq) stands in
for the symbolic executor. The Python driver gave `memory_results.json` with
the same rule in place of its executor, its helper profile and its input
reader. Those have the fixtures of
[body_execution](../body_execution/README.md).
