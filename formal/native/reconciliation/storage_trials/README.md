# Sparse RAM and tag storage

Use a Kamotsu built from the same checkout. Set `KAMOTSU` to its absolute
path, put Lean 4.30.0 and leanchecker on the path and run

```sh
STORAGE_CHECK_C=1 STORAGE_CHECK_LEAN=1 sh formal/native/reconciliation/storage_trials/test.sh
```

The two optional flags enable the C comparison and Lean replay. Without
them the test checks the native results against independent byte digests.
The script accepts a prebuilt checker as its only argument.

The [reader](src/main.mkt) checks seven unique fragments of the
authenticated runtime and verifies nine independent source edits. Probe
requests encode three little-endian words. The expected bytes come
from two independently updated stores over 48 keys. The optional C test
uses the [unchanged probe](../closure_storage.c) with [reduced storage
definitions](Layout.c.in). The Lean fixture uses 2,406 initial bytes,
5,146 independent rows and 341 pairs in which the second row needs
the first row's store. It checks all 27,818 events and seven edited
traces. These fixtures exercise the data formats and proofs. They do
not attest to the provenance of a policy object.

For the measured qualification see the [closure instructions](../closure_state.md).
The [host](../closure_execution.sh) selects `--run-storage`, binds the
parent execution and reconstructs the report with the original runtime,
driver and archived or fresh observations.
