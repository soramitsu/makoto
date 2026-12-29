# Direct-table capture

With Kamotsu built from this checkout, run these commands from
`formal/lean/audit/NativeProof` using the
[exported history](../payload_trace/README.md).

```sh
bash arena_capture.sh --history "$history" --audit
bash arena_capture.sh --history "$history" --headers --readback --sanitize
bash local_guard_capture.sh --history "$history" --submission-controls --all-swaps
bash local_reports.sh --evaluation --history "$history" --observe
```

The [input reader](src/main.mkt) checks the pinned C bytes and extracts
ordered records from the captured streams. JSON arrays, object fields
and large numeric values pass between readers as files. The driver
checks the source history against the ownership plan before compiling
any fixtures.

* [Allocation capture](observe.sh) checks the system allocator and all
  36 prefixes in the shared arena. Replay includes the final cleanup.
* [Header and transfer capture](headers.sh) joins the records for one
  process at a time. Guard, lookup and limit checks run against those
  same observations. Readback checks use seekable output files and
  compare the live primitive, payload, completed line and byte order.
* [Guard and assignment controls](guards.sh) check mutations against
  the independently generated plans and stage inputs for the local
  report readers.

The [proof generator](../capture_proofs/README.md) consumes the checked
outputs in a fresh directory. A successful capture establishes agreement
on this history. Lean and leanchecker separately check the generated
source modules.
