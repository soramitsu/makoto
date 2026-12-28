# Second-call mutations

With a Kamotsu from this checkout and an [exported table history](../payload_trace/README.md),
run from `formal/lean`.

```sh
bash audit/NativeProof/local_c_second_live.sh --history history --controls
```

The Makoto program receives an insert grant, a repeated refusal or a
removal miss after the first insertion failed. It changes one captured file
at a time. Each output line identifies the destination, expected rejection
and exact changed bytes in hex. The live C validator independently checks
that the change is effective, distinct and rejected for the specified reason.

Each allocator and sanitizer combination exercises 184 edits. The controls
include 3 replies, 29 allocation and ownership observations, 110 transfer
records, 15 searches, 12 lookups, 12 binary submissions and 3 journals.
