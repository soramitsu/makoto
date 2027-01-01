# Register-access permissions and exception fields

The [system-access checker](src/main.mkt) reads the permission cases
from Sail and resolves the corresponding C through the
[statement parser](../helper_syntax/src/main.mkt). The
[packet runner](../operand_proofs.sh) supplies the original helper
bodies, derived statements and pinned model to the following commands.

* `inspect` pairs all 32 arms, including failed guards, cleanup labels,
  first-match order and the default. It checks short-circuit conditions,
  the branch target guard, instruction slices and seven writes to the
  system-register syndrome. The outer gate uses exact Sail text and a
  [generated C comparison](../compiler_views) with consistent local renaming.
* `keys` checks the order of implementation-defined string tests and
  the assertion reached on the empty key.
* `matrix` emits a line of JSON counts, one skip byte per 17-bit key,
  then the answers for each exception level and host configuration in
  key order. The empty-key class has no Boolean answer.
* `driver` checks the model declarations and assembles the native trial.
  Its child process checks the failure location on one skipped key.
* `lean` renders the rule list as contiguous bit intervals. Lean checks
  the independent scans in [InnerSystem](../InnerSystem.lean).

Run `sh formal/native/reconciliation/system_access/test.sh` with a
matching checkout build of Kamotsu and jq on PATH. The synthetic fixture
provides its own labels and resolved statements. Its byte streams and
Lean source are checked against digests from the earlier independent
enumerator and writer. It exercises 25 rejection controls.
For the pinned model and request evidence use
[`check_inner system`](../inner-paths.md#reproduction), which calls
`operand_proofs.sh --run-system`. The [evidence notes](../inner-system.md)
describe the scope of that replay and its remaining assumptions.
