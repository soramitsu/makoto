# Collection obligation replay

From `formal/lean`, run

```sh
bash audit/NativeProof/kvstore_controls.sh
lake env bash audit/NativeProof/linked_library_coverage.sh --prove-helpers --prove-lemmas
```

The observer of the proof checker supplies the standalone collection and
linked store inventories. The shared host first checks the original statement digests.
The Makoto reader selects the 218 helper and 997 lemma obligations in
package order, excluding the ten table conclusions already checked by
the lookup and write proofs. It hashes the selected raw rows, so one site
cannot replace another with the same proposition.

The reader expands 272 table range proofs in distinct namespaces with
the complete original propositions. It returns the remaining names to
the common theorem-slot checker. The controls change inventory order,
repeat and substitute sites, remove checks and alter theorem templates.
Run the second command with Lean and leanchecker available to check the
instantiated proofs in both packages.
