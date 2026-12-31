# The scalar function after a grouped batch

The [host](../vector_scalar.sh) checks `_mk_fn7`, the function that finishes the rows after the last vector group. It takes both functions from a pinned timing driver and never runs them. The program explores every path from the entry and the three loop heads with the shared [instruction effects](../instruction_effects/README.md) and [access analysis](../access_analysis). Z3 decides the questions on its command line.

```sh
d=formal/native/reconciliation
sh "$d/vector_scalar.sh" --image "$image" --kind chain --mutations
sh "$d/vector_scalar.sh" --result --image "$image" --kind chain --mutations
sh "$d/vector_scalar.sh" --selector --image "$image" --kind chain --mutations
sh "$d/vector_scalar.sh" --controls "$e/niuepay-vector"
```

| Suite | Question |
| --- | --- |
| default | Every load, store, saved register, loop step and return of the 1,055 reachable words. The twelve guards of the other 472 words are proved false. |
| `--result` | The ledger, status and row count of every edge and return, against the equations of [`batch_model`](../batch_machine/README.md) and the assertions of [`suffix_results`](../suffix_results/README.md). |
| `--selector` | The count over 257 row kinds and the choice at 1,024 rows and 96 changes. [`vector_checks`](../vector_checks/src/selector.mkt) replays each register request, and `path_schedule` assigns the summands to the pairs. |

`--mutations` changes 18, 10 or 3 instruction words. The reader of each suite requires the stated reason for every refusal. `check.sh` runs one suite on code in plain files, without the image and its pins.

The contract at the call comes from the [grouped batch proof](../grouped-arm64.md). The caller supplies an aligned stack with 640 writable bytes and disjoint input columns. Memory may change between two loads. Vector arithmetic yields arbitrary values, so both choices of the selector must be safe.

## Differences from `vector_scalar.py`

- The reports have the same members and values apart from the Capstone version, which is absent.
- A refuted result names the edge and gives no model of the solver.
- Words outside the [operand decoder](../instruction_operands/README.md) stop the check. Bit fields, `EXTR` and wide products are accepted where no path reaches them.
- Python failed with its own error for some malformed words, such as a missing return register. This program refuses them with a text of its own.

## Test

```sh
sh formal/native/reconciliation/scalar_suffix/test.sh
```

Set `MAKOTO_DRIVER` to the self-hosted driver for this program and `path_schedule`. The other readers use `KAMOTSU`. `Z3` names the solver.

The test repeats 36 recorded observations, three whole runs with 31 changed words and 12 further refusals. `fixtures/ledger.gz` is a synthetic function of 1,527 words with a synthetic batch. It was written by hand for this test. It keeps the ledger arithmetic, the register and stack layout, the sampler and the instruction words that the edits change. The three reports and the refusals come from `vector_scalar.py` with Z3 5.5.0. The synthetic batch is none of the two pinned ones, so for this record `vector_entry.load_image` and `arm.unique` were replaced by functions that return the fixture. The checks of the image, its pins and its frame did not run then. All checks of `vector_scalar.py` itself did. The digest in a report covers this fixture only. The measured functions need the retained images. At the end the test silences each reader and Z3, [one call at a time](../batch_paths/silent.sh). No run may succeed without the answer. A question that Z3 leaves open gives `inconclusive ...` and never the refusal of a changed word.
