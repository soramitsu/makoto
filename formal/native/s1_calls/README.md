# S1 Windows proof plans

Build with a Kamotsu from this checkout. Run the plan checks at the repository root.

~~~sh
sh formal/native/s1_calls/test.sh
sh formal/lean/audit/S1/host_call_audit.sh --help
~~~

[The launcher](../../lean/audit/S1/host_call_audit.sh) calls Lean and Makotoc
and loads the reviewed releases. The [profiles](src/profiles.mkt) specify
the program, checked parents, new modules, theorem targets, probe inputs
and expected transcripts. [The planner](src/main.mkt) emits an assumption
audit that requires the named theorems to exist. It checks every theorem
in each selected module, including helpers.

* The host plans walk transitive imports in preorder. A changed Core, an
  absent dependency or a detached module stops the job.
  Use `sources-file ROOTS BASIS DIRECTORY` for generated lists of roots.
  It reads up to 1 MiB of whitespace-separated names from a file. The
  short form `sources NAMES BASIS DIRECTORY` takes the names as one
  argument. Both use the same import traversal and refusal checks.
* The Echo plans extend a checked base with local imports in stack order.
  Generated sources take precedence over similarly named files.
* The three reservation jobs can reuse the finite allocator proof. The
  heap and task jobs pair each Lean probe with its specified Core input.
* The contracts job uses [s1_contracts](../s1_contracts) for receipt
  staging and program verdicts. Reusing service proofs changes which
  modules are compiled. It leaves the theorem audit intact.

The source input is a sequence of alternating UTF-8 module names and texts,
each terminated by NUL. Duplicate definitions are invalid. Only simple
module names are opened in the S1 directory. Fully qualified dependencies
must be provided by the base.

The tests compare ordered plans and generated Lean against hashes captured
from the original drivers. The Echo test reads actual Lean sources above
an opaque set of parent names. The small graphs check dependency order,
the two allocator routes and changed evidence. They do not certify parent
objects or run a Windows service. For package replay, follow the commands
in [the task list](../../../docs/native-proof-tasks.md) with the corresponding
trusted parent directories, observations and reviewed archives.

## Generated service proofs

`release-parents FRESH PRIOR EXTRA` reads two streams of NUL-terminated
module and source pairs and a list of additional root names. Fresh modules
include `MakotoPkg.Defs`. The planner follows external imports in source
order, checks the v2 library digest when reached and returns the ordered
cache keys. An unresolved dependency stops the replay. The
[driver](../../lean/audit/S1/windows_claims.sh) compares every reused
source against the corresponding checked file before loading its object.

`theorems ROOTS MODULES TARGETS` consumes three files with whitespace-separated
Lean names. It emits the Lean assumption audit used after `leanchecker` has
replayed the definitions and generated modules.
Large lists of modules and conclusions each use groups of up to 768
names. The generated audit concatenates each list in input order before
checking it. Separate declaration names keep the two lists distinct
even when their group boundaries coincide. This limits literal size
in Lean's code generator without truncating the audit.
