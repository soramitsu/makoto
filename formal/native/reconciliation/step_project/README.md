# Independent instruction replay

Use Kamotsu built from this tree, a POSIX shell, jq and the standard
file utilities. Run the portable tests from the repository root.

```sh
d=formal/native/reconciliation
sh "$d/step_archive/test.sh"
sh "$d/step_project/test.sh"
sh "$d/entry_pieces/test.sh"
MAKOTO_TEST_STEP_HISTORY=1 sh "$d/step_controls/test.sh"
sh "$d/step_replay.sh" --controls
```

For the [full run](../grouped-arm64.md), set `PYTHON` to the vector
environment's interpreter. Only the shared retail audit needs the Python
observer. The [launcher](../step_replay.sh) stages source inputs, starts
the external tools and stops on a failed check. Use a fresh output
directory. Supply each flag once. Use `--archive` for recorded data or
`--runtime` and `--gmp` together for a new capture. Both routes check
the canonical image, retail columns and boot request before replay.

* The [recording reader](../step_archive) copies the 105 inputs privately.
* The [heap reader](../heap_witnesses) emits the heap plan and two
  generated sources. The [project reader](src/main.mkt) adds 25 operational
  modules and compares the compiler version and module order against
  the fresh proof results. The portable fixture uses two placeholder
  sources and modeled compiler replies. Its digests cover the original
  source order, declaration targets and report format.
* The [runner launcher](runner.sh) checks the five sources used for C
  generation before and after linking. The [execution reader](../step_controls)
  reconstructs the schedule, checks publication and requires the expected
  failure after each of twenty damaged prefixes. Both the integrated and
  independent audits use this launcher.
* With `--correspondence`, the [caller reader](../entry_pieces) extracts
  17 pieces. The project reader combines their modules and reports with
  the independently generated decoder and branch checks.

The final report distinguishes live capture from archive replay. The
Lean execution is a separate executable check. The kernel does not
reduce the entire recorded instruction stream. For an optional test of a
local recording and a trusted runner, see the [runner controls](../step_controls).

The archived runner source still names the historical Python command in
a comment. The source bytes are part of the integrated report identity.
Use `sh formal/native/reconciliation/step_replay.sh` for current runs.
