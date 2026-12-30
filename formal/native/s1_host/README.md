# S1 host-call audits

Set `KAMOTSU` to the compiler from this checkout and run these commands
from the repository root.

```sh
sh formal/native/s1_host/test.sh
sh formal/lean/audit/S1/host_call_audit.sh --help
```

The [job table](jobs) lists the inputs of each job. Every job needs
`--work NEW`. Provide each named directory with its corresponding
`--NAME DIR` option. The compiler argument takes an executable path.
Question trees come from a completed
[host comparison](../s1_comparison/README.md) with declarations enabled.
Use only trusted parent trees built with the same Lean toolchain.
The [host plans](../s1_calls/README.md) specify the source checks,
theorem inventories and probe expectations. The release readers bind
the canonical Core, Ukehi transcript, observations and Ofuda before the
program-specific checks. The commands require the original release inputs
for qualification.

The [driver](../../lean/audit/S1/host_call_audit.sh) runs the compilers and
observers. Its Makoto helpers check arguments, match the dependency
lists, pair probes and samples, build Echo proof jobs and prepare the
ordered subset report. The [subset driver](subset.sh) checks body
selections, call obligations and entry safety against the same Windows
inputs. It separates scalar certificates from conditional results.
The [Echo audits](echo.sh) regenerate the original claims and row sources
before accepting cached parent modules. The [scheduler checks](scheduler.sh)
bind task ownership, worker dispatch and clock probes to those inputs.
The [heap](heap.sh) and
[contracts](contracts.sh) jobs use the same proof scheduler. Optional
service caches can supply only the dependency closures selected by the
contract plan.

The small tests cover argument selection, unambiguous module framing,
proof requests, probe output and reporting. They require no Windows
archives. Full runs also require the checked parents and Lean. Inputs
from modeled packets are useful for regression testing. They do not
establish review provenance.

The `task-levels` job reuses the completed `echo-worker-clock` tree
via `--clock`. Its earlier constructor proofs import the generated
Echo rows. The driver also needs `--questions`, `--claims`,
`--composition`, `--contracts`, `--reviewed` and `--provider`.
It rereads all Windows release inputs after the probe and compares
each with the original snapshot. The graph check alone establishes
neither scheduler progress nor a source postcondition.
