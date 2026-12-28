# Descriptor readback and byte order

From `formal/lean` using a Kamotsu built from this checkout, run the
standalone fixture or add an [exported table history](../payload_trace/README.md).

```sh
a=audit/NativeProof
bash "$a/local_submission_controls.sh"
bash "$a/local_submission_controls.sh" --history history --all-swaps
python3 -B "$a/local_guard_capture.py" --history history --readback
```

The C observer reads back each submitted write from the actual descriptor.
The Makoto reader tracks open descriptors independently, checks the observer
copy against that readback, and compares the five raw files and completed
lines. The standalone fixture includes an embedded NUL, 12 binary edits
and three changed observer programs. Both ordinary and sanitized builds run.

The `schedule` command receives a line journal, Core table cases and payload
owners. It reconstructs the owner and reply prefixes that span other writes.
`order` checks the destination of every submitted byte against that prediction.
The live fixture moves each of 35 input prefixes past the lookup. Every
complete line and file must still match and the byte schedule must reject it.
For System, Reuse and Fresh the `--all-swaps` control checks 1,177 adjacent
cross-file exchanges per capture, including 121 within unfinished lines.

The [per-file call plan](../submission_plan/README.md) checks primitives and
call boundaries separately. The [output journal](../output_journal/README.md)
checks the order of completed lines. The existing C capture host supplies
raw observations to all three native readers.
