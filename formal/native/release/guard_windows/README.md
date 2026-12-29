# SHA and Text stack guards

The [guard host](../guard_package.py) observes the linked instructions
between the canary save and reload. The independent [finalizer](../../sha_final.py)
and [digest](../../sha_digest.py) interpreters check memory accesses,
output bytes and the success result. Makoto checks the observed paths
and generates the Lean propositions and report entries.

* `final` groups writes by instruction, kind and region and takes the
  smallest interval covering each group. It checks the padding call
  against the linked target, accounts for every instruction except the
  failure exit and restricts wrong-width writes to the private stack.
  The two finalizers cover 64 SHA-256 residues and 128 SHA-512 residues
  for each of four tags and both output-width classes.
* `digest` checks the indexed-store mask and store against the raw
  words. The report retains each observed write. The Lean proof needs
  each distinct destination range once, so the generator sorts the
  ranges with [byte_index::sort](../../../../std/byte_index.spec.mkt)
  and combines equal destinations. Four routines cover eleven cases,
  including the schema hash and all four SHA-512 tags.

* `text` accounts for 43 writes across the public constructor and the
  closed fixture, including 11 zeroing instructions in each. It uses
  the linked words, stack depths, Darwin copies and certified callee
  effects. A Lean control redirects the fixture's eight-byte suffix
  store to the saved guard and checks that this write is unsafe.

Each SHA mode proposes one altered instruction. The host runs the changed
caller on a private copy of its bytes and requires the observer to
report a write overlapping the saved guard. Lean independently checks
the range proofs and the proposed overlap. The host runs leanchecker
on the compiled module before publishing the report.

Run the small synthetic tests with a Kamotsu built from this checkout.
The replay commands need the linked image, its matching Core, an output
directory and the toolchain pinned by `formal/lean`.

```sh
sh formal/native/release/guard_windows/test.sh
python3 -B formal/native/release/guard_package.py "$image" "$core" "$work/final" --mode final
python3 -B formal/native/release/guard_package.py "$image" "$core" "$work/digest" --mode digest
(cd formal/lean && lake build Makoto.Utf8 Makoto.NativeLoops)
python3 -B formal/native/release/guard_package.py "$image" "$core" "$work/text" --mode text
```

The commands write `FinalGuard.lean` with `final-guards.json`,
`GuardDigest.lean` with `digest-guards.json` and `TextGuard.lean` with
`text-guards.json`. The Text replay first checks `TextObjectCandidate`
and `TextFixtureDomains`. The full guard package replays all three
families automatically.
