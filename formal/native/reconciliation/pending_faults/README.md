# Pending faults on the reset path

Run from the repository root with Kamotsu from this checkout.

```sh
d="$PWD/formal/native/reconciliation"
sh "$d/pending_faults/test.sh"
python3.12 -OBS "$d/dispatch_audit.py" --reset-faults --controls --packet "$prior" \
  --reference "$packet/arm64/thumb/collection" --archive "$packet/arm64/compiler/pending"
```

The shell test uses a C fragment and synthetic traces for 17 A32 and six
T32 inputs. It checks selection order, the insertion point, the repaired
observer and header, build identities, the Lean cases and the complete
report. Both stopped-only and paired comparisons run. The second command
reads the [dispatch qualification](../dispatch-pending.md) and the prior
model's dispatch probes. It checks 13 changes to the retained data without
compiling or executing anything from the packet.

The [Makoto program](src/main.mkt) selects 23 cases from the 164,361
dispatch probes, retaining the first occurrence of each word and ISA.
The cases cover 19 tags. The [host](../dispatch_audit.py) stages the
pinned Sail library, invokes the compiler and runs the two observers
when asked for a fresh collection. Archive mode only reads data.

The program compares every one of the 55 fields in
each of the first 12 machine states against the independent boot history.
A coordinated edit to both logs must still fail. For T32 it also checks
the order of the halfwords in RAM. The last line in the stopped trace must
record the constrained exception at the expected PC with the expected
encoding, instruction and SEE. The repaired trace must have the same
history, the fault state, and a matching escape.
