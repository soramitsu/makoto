# Checked word-store replacements

The two archived word-store projections retain their exact source hashes. Makoto replaces the reflected proof body, enables the strict axiom audit and constructs the comparison namespaces. A separate Lean process checks definitional equality of the full theorem types and the run functions. The control changes the ARM64 store from X2 to X1 and shows the resulting wrong byte on a fitted input.

From `formal/native/release`, provide the original prepared image, signed Core, archived Lean source, matching prepared receipt and a disposable output directory.

```sh
./kernel_words.sh header "$image" "$core" "$archive/HeaderWordStore.lean" "$receipt" "$out/header"
./kernel_words.sh frame "$image" "$core" "$archive/FrameWordRange.lean" "$receipt" "$out/frame"
```

The variable-offset comparison imports the archived compiled module from the same directory as its source. Both commands enforce the prepared image digest `25b4ccf4b1b1364ea2479dfe7aae998ab6f159b6ad8a9695d0fa4e6066e268cb`. Use the prepared CRC machine receipt to recheck the full dependency closure.

```sh
./prepared_kernel_words.sh --image "$image" --proof "$prepared_input/prepared-crc-machine.json" --out "$out/whole"
```

The [native audit](src/audit.mkt) binds the receipt to the release pins and
the archived source and object hashes. It orders the affected importers,
selects the five replacement proofs and checks both axiom inventories.
The [project driver](project.sh) calls the independent symbolic interpreter
for the original and changed stores. Makoto extracts the instruction range,
edits the register and reconstructs both Lean sources. The [closure driver](replay.sh)
asks the [module reader](../module_identity/README.md) for its live import
graph and file identities, runs Lean and leanchecker on the scheduled
declarations and replays the two dependent SAT obligations.
The resulting `kernel-words.json`
records the replacement names, removed axioms, retained assumptions and
source and object digests.

Run `./kernel_words/test.sh` to check instruction edits and invalid evidence. Supply both original Lean files in the order above to compare the replacement and interface digests with the archived generators.
