# Binding the String and store obligations

From `formal/lean`, with Kamotsu from this checkout available, run

```sh
lake build Makoto.V2 Makoto.Proof.Seq Makoto.Proof.Termination
lake env bash audit/NativeProof/text_contracts.sh --kvstore
lake env bash audit/NativeProof/kvstore_decrease.sh --release
bash audit/NativeProof/kvstore_controls.sh
```

The first audit builds the [observer](../production/linked_store.mkt) of
the production front end and obligation generator and the binder in a
temporary directory. `MAKOTO_SEED` names the compiler that builds the
observers. `MAKOTOC`, `CORE_EMIT_C`, `LINKED_STORE` and
`EXECUTION_OBSERVER` select prebuilt programs.
The observer regenerates the raw declarations and propositions from
source. The binder verifies the reviewed declaration hashes, the
standalone inventory and every goal digest, including the linked goals
outside String. It then substitutes each String proposition exactly once
and checks for an executed assumption check on the same theorem.

The linked inventory must have the same 206 String IDs, classes and
statements. Its goal hashes include the actual declarations of that
package. Lean elaborates each module under those declarations and
leanchecker replays it. The controls change the ordered inventory,
propositions, theorem slots and assumption checks, then restore the exact
original bytes.

Run `bash audit/NativeProof/linked_text/test.sh` to test the observer and
the binder together. It changes one line of the library in four ways that
the front end accepts, and five parts of the observation. Each change must
be refused for its stated reason, and the unchanged library must be
accepted in the same run. This test does not need Lean.

The [coverage driver](../linked_library_coverage.sh) uses the same binder
for the text, collections and kvstore modules when given `--prove-all`.

## Store descent and return statements

The [store driver](../kvstore_decrease.sh) uses the `store` mode of the
same observer on the linked store. The [reviewed pins](store.json) cover
the full ordered inventories of kvstore (340), main (74) and the public
HashMap operations (95). The binder first accounts for individually
reviewed statements and all ten early exits. Every other slot consumes
one of the remaining IDs once. Each raw proposition is hashed with the
emitted declarations and the rules-2 prelude before insertion.

The [edge theorem](../StoreReplayEdge.lean.inc) takes the exact parameters
and domain of the production replay function. The two negative controls
invert the inequality and weaken the input guard respectively. Each has
to fail at the expected `omega` line. For a fresh trace file, append
`--traces FILE` to the store command. The driver writes the file only
after those controls and the Lean checks pass.

To compare an existing [coverage report](../linked_coverage/README.md),
append `--coverage REPORT --kamotsu PRODUCER`. Using `--coverage-only`
checks the report, declaration and theorem identities and skips the
Lean proofs. It cannot export traces.
