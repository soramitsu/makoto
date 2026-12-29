# Direct-table stream reader

Run `bash observer_stream/test.sh` from `formal/lean/audit/NativeProof`
with a Kamotsu built from this checkout. The test builds a disposable
package unless `OBSERVER_STREAM` names an existing executable. It checks
the zero-call cleanup, framing, scalar spelling, 35 search rows and the
clock shared by the transfer and lookup logs.

For the complete C comparison, supply an exported direct-table history
containing `process.c`, `table_cases.json`, `payload_owners.json` and
`arena.json`.

```sh
bash arena_capture.sh --audit --history "$history"
bash arena_capture.sh --audit --history "$history" --sanitize
bash local_reports.sh --evaluation --history "$history" --observe
```

The capture adapter in [`arena_inputs/observe.sh`](../arena_inputs/observe.sh) passes raw files to the Makoto
reader. Every argument following the mode names a file. A failed read
returns 1 without an incomplete result.

* `lines` checks printable ASCII, spacing and final line endings.
  `search` also checks the typed records and the per-row clock.
* `owners` takes a compact ownership plan and a decimal prefix length.
  `arena` takes the captured log, the expected owner lines and two flag
  bytes for reuse and descriptor observations. It retains cleanup as the
  final group, including for a zero-call prefix.
* `answers` serializes compact rows and request sizes in C field order.
  `table_replay` checks the values independently before the adapter
  compares the complete reply bytes.
* `check` pairs every transfer marker with the matching lookup record.
  `project` additionally checks coverage and placement before emitting
  the marker-free transfer body, lookup phases and complete timeline.
* `wire-edits` and `stream-edits` check 40 and 74 changes per complete
  observed run. `crossings` delays each of the 35 exits and checks ten
  malformed phases. `swaps` checks 182 adjacent exchanges, including
  162 with equal clock ticks.

Qualification used the System, Reuse and Fresh layouts with ordinary C
and ASan/UBSan. The six captures agreed with the original readers on all
684 changed inputs. The native release replayed 1,479 obligations and a
locked build reproduced the executable and Ofuda. These checks cover the
reader and its controls. The separate Lean replay checks the emitted
proofs.
