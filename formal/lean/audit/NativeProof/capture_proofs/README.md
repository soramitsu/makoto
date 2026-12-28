# Observer evidence

From `formal/lean` with an [exported table history](../payload_trace/README.md),
run the live checks and the native emission smoke test.

```sh
a=audit/NativeProof
python3 -B "$a/arena_capture.py" --audit --history history
python3 -B "$a/arena_capture.py" --audit --history history --sanitize
bash "$a/capture_proofs/test.sh" history
```

For full Lean and leanchecker replay, use a new output directory and the
matching pinned store checkout with the Lean dependencies built.

```sh
lake env python3 -B audit/NativeProof/kvstore_controls.py --lean --export-history history-new
```

The [capture adapter](../arena_capture.py) collects all 36 prefixes and
checks the portable arena trace against the export, including its final
newline. For the Lean run, the [source generator](src/models.mkt)
checks the submission order of [148 models](models.txt) and
[251 direct C dependencies](direct.txt). Eight sources use the captured
arena offsets or the independent provenance, scope, path and branch
projections. The smoke test compares these eight sources with the
reference digest and checks all 399 files in order. It also rejects a
repeated template marker and a missing final newline.

The same adapter passes the original byte
streams, positive observations and changed C runs to Makoto. It keeps
the raw addresses, stdio submissions and wide descriptors in a disposable
project. The [driver](../capture_proofs.sh) runs in that project.
It combines the [transfer reader](../transfer_proofs/README.md),
[byte stream packer](../transport.sh) and
[observer evidence generator](src/main.mkt). Three invocations supply
one arena module, two untagged search modules and 47 joint execution
modules. The joint run includes the two search modules again, this time
with the addresses from the instrumented process.

The generator checks the observer manifest, template fields, layout
agreement for address-free projections, frame timestamps, operand order
and control counts. It preserves all three 64-bit descriptor words.
The [templates](templates) retain the original declarations, kernel
checks and axiom checks. The smoke test checks emission and rejects a
missing control list, truncated manifest and missing template field.
Only the full replay submits the emitted modules to Lean and leanchecker.
