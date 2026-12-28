# Payload ownership and cleanup

From `formal/lean` with the Lean dependencies built, export a fresh history
to a new directory and check the C observations against the ownership model.

```sh
lake env python3 -B audit/NativeProof/kvstore_controls.py --lean --export-history history
bash audit/NativeProof/payload_audit.sh --history history
bash audit/NativeProof/payload_audit.sh --history history --sanitize
sh audit/NativeProof/payload_trace/test.sh history
```

The driver uses `process.c` and `table_cases.json` from the history and
compares the regenerated record with `payload_owners.json`. The Makoto
model predicts allocation identities, ownership transfers and release order
from the Core calls independently of the C observer. The observer runs
the program for every prefix from zero through 35 calls. The audit checks
all 36 cleanups and exercises changes to the recorded lifetimes, C release
order, empty payloads, keys and requested capacities. The standalone
fixture also uses `jq` to change the Core records and payload observations.

The Lean host calls `payload_audit.sh --history DIR --modules NEW_DIR`
while assembling a history. This mode writes the checked record and the
20 Lean modules, then prints the module names in dependency order. Only
the host runs Lean and leanchecker on the generated sources.
