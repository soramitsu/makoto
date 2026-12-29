# A refused first insertion

From `formal/lean` with a Kamotsu built from this checkout, run the
independent controls, then use an [exported table history](../payload_trace/README.md)
for the live check.

```sh
a=audit/NativeProof
bash "$a/local_c_refusal_controls.sh"
bash "$a/local_c_direct_live.sh" --history history --first-refusal
```

To use archived C, add `--sources DIR` containing `plain` and `observed`.
The plain translation must match the history. Both programs run in ordinary
and ASan/UBSan builds. The existing guard capture still checks the original
35 commands. Makoto compares all 5,888 reply bytes across builds. Omitting
`--first-refusal` stops there.

The five [inputs](cases.json) are byte vectors from
`NativeProof.LocalCCleanup.Cases.casesToCheck`. Each gets a fresh process.
Makoto predicts the reply, ownership, grants, releases and final cleanup.
It uses the measured payload addresses to reconstruct the two descriptors
and checks the selected hash bucket, saved pair, failed growth, drop sites
and guard decisions. The [submission recipes](../submission_plan/README.md)
expand predictions into primitive calls. The [trace reader](../submission_trace/README.md)
checks descriptor readback, file contents and line completion order. The
live checker then checks the leading owner calls and the entire suffix.
The two observed builds each check 243 snapshot calls across the five cases.

The [transfer fixture](transfer.txt) and [literal writes](writes.txt) supply
independent expected records for the synthetic controls. Each write line
starts with the destination and primitive. A trailing `\n` encodes a line
feed. The controls reject 171 changes to the transfer suffix, 126 changes
to primitive calls and one reversal of the predicted allocation addresses.
All altered submissions must still reproduce the descriptor bytes and the
line journal before the primitive comparison rejects them.
