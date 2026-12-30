# Windows write schedules

The [schedule](src/schedule.mkt) declares the seven linked writer layouts,
six failure scenarios, model imports, namespaces and proof stages. The
[driver](src/main.mkt) renders the Lean enumerator, validates each frame
and successor list, splits work into six-frame reductions and 36-frame
modules, then constructs the graph union and proof report.
[Diagnostic controls](src/controls.mkt) prepare the distinct pair arrival
and stack-independence proofs. The [process host](../refine.py) invokes
Lean, leanchecker and the compiled enumerator, joins concurrent batches
and publishes the reports after all checks succeed.

Prepare `MAKOTO_DRIVER` as in the [portable controls](../README.md#portable-self-hosted-controls).
Run from the repository root with jq, xxd and shasum on PATH.

```sh
sh formal/native/windows/write_sources/test.sh
```

The [reference digests](reference.sha256) cover the previous drivers'
outputs for x86-64 and Arm64. Each fixture binds 69 writer and 136
diagnostic module submissions after enumerator compilation. It includes
the 44 generated writer and 86 generated diagnostic Lean files, reached
observations and control theorem names. The PE fixtures are synthetic.
The [Core checks](../core_links/test.sh) exercise the Core and release
inputs separately. The portable test uses empty stand-ins at those calls.
No fixture PE or archived Lean file runs during this comparison.

Use a fresh directory for each checked schedule. Given a trusted Windows
export and an existing entry proof archive, run the following with the
pinned Lean toolchain and the matching release tools on PATH. The
Python host still needs the Windows release and Core qualification tools.

```sh
for arch in x86_64 aarch64; do
  for kind in writes diagnostics; do
    python3 -B formal/native/windows/refine.py "$kind" "$arch" --jobs 2 \
      --inputs "target/windows-inputs/$arch" \
      --report "target/windows-proofs/$arch/results.json" \
      --output "target/windows-proofs/$arch/$kind"
  done
done
```

The [cross-target check](../compare_targets.py) takes the recovered PE
bytes, frames and links as inputs. It compares every regenerated source
and binds the report to the exact parent bytes. Lean replay establishes
the graph and schedule theorems. See the [Windows audit](../README.md)
for producer authentication and qualification commands.
