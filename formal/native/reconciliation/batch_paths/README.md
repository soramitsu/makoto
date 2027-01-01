# Paths of the linked batch

The [host](../batch_paths.sh) proves the entry and the three inductive cuts of a linked ARM64 batch. This program runs the [symbolic machine](../batch_machine/README.md) and prints the questions. Z3 5.5.0 decides them on its command line. The LRAT certificates go through [`path_formulas`](../path_formulas/README.md) and [`path_evidence.sh`](../path_evidence.sh), which use no solver.

```sh
bash formal/native/reconciliation/batch_paths.sh --observations BODY --mutations --lrat DIR
bash formal/native/reconciliation/batch_paths.sh --image MEASURED --replay DIR
bash formal/native/reconciliation/batch_paths.sh --circuit-controls
```

`BODY` holds the raw instruction words. `--image` takes them from a linked program with [`batch_image.sh`](../batch_image.sh) and requires one of the [pinned bodies](../timed_closure/caller-links.json). `--machine DIR` certifies the Core rows of an archive through [`adaptive_rows.sh`](../adaptive_rows.sh).

- `--mutations` changes 19 or 20 instruction words after extraction. Each of the first 14 or 15 must give a counterexample to its own cut. The other five must be refused for the stated reason.
- An answer other than `unsat` stops the proof. So do a missing answer, an error message and a count that differs from the number of questions.
- The selector may leave any count in X8 for the scalar proof. First [`symbolic_circuit`](../symbolic_circuit) checks that the linked instructions sum the 256 comparisons of neighbors. The questions and the certificates hold for any count, so they cannot show a wrong selector. Every route, also `--image` with archived certificates, makes this check itself.

Set `MAKOTO_DRIVER` to the [self-hosted driver](../../toolchain.sh) for the tests and `KAMOTSU` to a compiler from this checkout. With `KAMOTSU` the host also checks the obligations of the readers that it builds. `Z3` names the solver.

```sh
bash formal/native/reconciliation/batch_paths/test.sh
bash formal/native/reconciliation/batch_paths/callers_test.sh
```

The test runs without an archive. Its three bodies were written by hand for the three layouts. They are not the measured batches, whose certificates are in the machine archives. `cases.json` has the digests and refusals that the Python engine gave for these bodies and for 68 changed copies. The engine ran with every check in place. Copies that made it fail with an error of Python or Z3 are not in it, because this port refuses them with its own text. A small stand-in for the solver checks how the host reads each kind of answer. If Z3 is present, the test also proves the 90 questions of one body and its 19 changes.

A program that ends with status 0 but prints nothing has not answered, and a host must refuse it. A reader that is missing or ends by a signal or a time limit has not refused anything either. A control that expects a refusal then stops with the status of the reader in its text. A host that gets a signal itself ends with status 143, not with the 1 of a refusal. [`silent.sh`](silent.sh) silences the calls of a host one at a time. The second test does this for [`adaptive_rows.sh`](../adaptive_rows.sh), [`adaptive_verify.sh`](../adaptive_verify.sh) and [`payment_verify.sh`](../payment_verify.sh) with a stand-in for every program, so it needs no build and no archive. The two RUP readers and `path_controls inventory` answer by their status only. Silence is their normal success.
