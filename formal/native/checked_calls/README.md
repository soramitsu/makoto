# Linked caller checks

Run `sh formal/native/checked_calls/test.sh` with Kamotsu from this
checkout, jq and shasum. A first argument selects an existing executable.
The fixtures contain machine words, linked targets and release observations
for regression tests. During verification the [host](../checked_workers/replay.sh)
gets all of these from the supplied image and Core.

The [interpreter](src/machine.mkt) checks AArch64 registers, stack bounds,
byte identities across vector transfers, call arguments and callee-saved
registers. The finite cases distinguish the comparison outcomes that
control the code. The [collection](../Collections.lean) and
[span](../SpanCalls.lean.inc) lemmas justify the partitions. On a failed
read only the tag is promised, so padding and payload bytes carry separate
unknown values. An encoder must preserve untouched fields and padding.

| Mode | Input after mode | Output |
| --- | --- | --- |
| `collection` | selection | Counts, two tail-call packets for [length_read](../length_read/) and the Lean source |
| `project` | selection and release tables | Collection source from the independent [release decoder](../release/reader_calls/) |
| `spans` | selection and SpanCalls.lean.inc | Coverage and the span caller statements |
| `span-project` | same, then released string rows and PCs | Span statements using the optimized reader |
| `bind` | span selection | Function IDs after both source pins agree |
| `tagged`, `tag-project` | selection, plus projected rows in the latter mode | Counts and [tagged reader](../tagged_read/) input |
| `encoders` | selection | Counts and [encoder](../encoder_calls/) input |
| `put-span` | routine, prefix target and memcpy addresses | Coverage for the disjoint and empty copy paths |
| `rows`, `control` | routine, module, name and targets, plus mutation arguments in control mode | Visited byte offsets and states |
| `loans`, `tags` | routine and [loan axes](../release/writer_domains/) or [store cases](../release/slot_paths/) | Distinct call observations or store sites, visited offsets and validity |

A failed loan replay can return the observations preceding a bad call
so the independent loan checker can diagnose it. The host rejects every
such result. Text and wide loan observations check delegation only.
Their result checks remain separate.

For a checked collection replay with the three executables on PATH,
run these commands from this directory.

```sh
image ranges "$image" "$core" > "$tmp/ranges"
core_tables select "$core" collection.json "$tmp/ranges" "$image" > "$tmp/selection"
checked_calls collection "$tmp/selection" > "$tmp/checked"
```

`core_tables select CORE PLAN` computes the ordered function and type
digest. With `secondary` it computes the second, unwrapped function-list
digest independently. With `index` set to true it returns the full name
index for use by other local observers. Adding RANGES and IMAGE restricts
the IDs and machine bodies to the selected functions and extra targets.
The plan files in this package are local checker inputs.

The reference comparison covered 600 checked collection states, 672
projected reader states, 708 span states and 96 field marker states.
All 410 collection and 623 wrapper low-bit edits agreed. On the checked
fixture and each of two signed images the records matched for all 55
pre-call observations and 576 tag-store cases. The 74-word `put_span`
path was exercised on reconstructed blocks. Only those positions and
two direct targets are checked, and the three available linked layouts
use different code. The [negative control driver](../span_calls.sh)
therefore stops on unsupported originals.
