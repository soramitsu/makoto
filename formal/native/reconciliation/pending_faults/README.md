# Pending faults on the reset path

Run from the repository root with Kamotsu from this checkout.

```sh
d="$PWD/formal/native/reconciliation"
sh "$d/pending_faults/test.sh"
python3.12 -OBS "$d/dispatch_pending.py" --controls --packet "$prior" \
  --reference "$packet/arm64/thumb/collection" --archive "$packet/arm64/compiler/pending"
```

The shell test uses a C fragment and synthetic traces for 17 A32 and six
T32 inputs. It checks the exact insertion point, the emitted Lean cases,
and both the stopped-only and paired comparisons. The second command
reads the [dispatch qualification](../dispatch-pending.md) and the prior
model's dispatch probes. It checks 13 changes to the retained data without
compiling or executing anything from the packet.

The [Makoto program](src/main.mkt) compares every one of the 55 fields in
each of the first 12 machine states against the independent boot history.
A coordinated edit to both logs must still fail. For T32 it also checks
the order of the halfwords in RAM. The last line in the stopped trace must
record the constrained exception at the expected PC with the expected
encoding, instruction and SEE. The repaired trace must have the same
history, the fault state, and a matching escape.
