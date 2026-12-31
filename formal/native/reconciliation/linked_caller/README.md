# Callers of the grouped chain

This program replaces the symbolic part of `vector_caller.py`. It executes the linked words around the grouped batch: the thunk, the closure, the batch adapter, the moved assertion handler and both exits of the shared panic counter. [`vector_caller.sh`](../vector_caller.sh) runs it together with the image readers and Z3.

* `constants` checks the moved strings, vtables, location records and dyld fixups against an `image index`.
* `follow` replays the assertion at its new addresses with [`runtime_analysis`](../runtime_analysis), follows the counter for every old count and answers a list of instruction edits.
* `callers` follows all 16 calls with [`access_analysis`](../access_analysis). The assertion call is the only word of the closure that moved. Its target is checked before the original word takes its place. No adapter instruction may write `v8` to `v15`.
* `layout` prints an integer script. Z3 must find a layout of the 13 objects and refute every overlap, wrap and misaligned column.
* `words` and `effects` compare 479 words with the p-code of the SLEIGH engine through [`pcode_effects`](../pcode_effects). `effects` also gives the 17 formulas whose refutations are kept as certificates.

```sh
sh formal/native/reconciliation/linked_caller/test.sh "$Z3" [EXECUTABLE [ENGINE]]
sh formal/native/reconciliation/vector_caller.sh --controls --engine ENGINE
```

ENGINE is the output directory of [`engine.sh`](../pcode_effects/engine.sh). The expected answers in `fixtures/edits.json` and `fixtures/changes.json` came from the Python program. A fifth member gives its wording where that differs, usually because Capstone still decoded a changed word that the Makoto decoder refuses. `fixtures/link.gz` is a zero-filled image that holds only the checked constants and names, with its index in `fixtures/index.json`.

Neither program covers the batch, the TLV resolver or the diagnostic routine. The two memory events of LDADD are compared in order. Atomicity and other threads remain open.
