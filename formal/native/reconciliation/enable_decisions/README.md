# SVE access decisions

[The native reader](src/main.mkt) executes the Sail and generated C helper
trees for `CheckSVEEnabled` and its four Boolean controls. The
[host](../operand_proofs.sh) runs this reader after checking the
[register and exception boundary](../enable_boundary/README.md).

Pass files containing the field map, EL3 cases, Sail functions and C
functions, in that order. Each function row contains a name and a pair
of parameter names and statements. Sail has nested branches and slices.
C has resolved jump targets, local assignments, conversions and explicit
exception updates. Each interpreter maintains its own call frames and
observations. When a computation demands an unknown field, the reader
retries that computation for every possible value of the field, keeping
the earlier choices. It interns the resulting decision nodes independently
for each language and collapses branches whose outcomes all agree.

The two output columns must agree on every node, root, completed path
count and EL3 outcome. Every supplied helper must be visited. The reader
rejects invalid field widths, unsupported operations and exhausted bounds.
The limits include 64 selectors, 64 functions per column, six bits per
selector and 100,000 attempts per graph. The
[table generator](../enable_matrix/src/main.mkt) uses both columns to
emit the Lean definitions.

The separate `--sites` mode takes the label, call and target lists. It
checks all 176 calls against the referenced labels and rebuilds the sorted
distinct target names.

Run `sh formal/native/reconciliation/enable_decisions/test.sh` with
Kamotsu and jq on PATH for a small graph, call bindings and 11 rejection
cases. [Full replay](../inner-enable.md) checks 2,146 completed paths per
language, 24 native EL3 observations, 15 mutations and the Lean proofs.
