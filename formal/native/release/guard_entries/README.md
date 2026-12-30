# Guarded entry observations

The [guard driver](../failure_flow.sh) binds routine names and Core
indices to the ranges in the linked image. The observer checks each
entry against the [independent guard decoding](../guard_observer/README.md)
and supplies the exact selected words to its interpreter. The constructor
check compares both initial states. The other modes run an additional
observation on an edited instruction, checking the original word first.
The frame interpreter receives the proposed edit alongside the original
linked image. The SHA interpreters receive the changed routine.

With a Kamotsu built from this checkout, jq and xxd, run the small
fixture from the repository root. It checks constructor slices,
selection of closed functions, the permitted unguarded stub and four
edits from a linked release. It also checks the changed X8 return slot,
Text depths, update calls, source identities and aggregate receipts.
The fixture exercises 32 rejection cases.

```sh
sh formal/native/release/guard_entries/test.sh
```

For full proof replay, set `image` and `core` to the library and its
Core JSON and use the pinned Lean toolchain. The Unit and Text modes
use Python 3 for the independent Core evaluator. Each mode writes its
report only after Lean and leanchecker have accepted the generated file.

```sh
run=formal/native/release/failure_flow.sh
sh "$run" --mode initial "$image" "$core" "$guards/init"
sh "$run" --mode final "$image" "$core" "$guards/final"
sh "$run" --mode digest "$image" "$core" "$guards/digest"
sh "$run" --mode sha-fixtures "$image" "$core" "$guards/sha_fixtures"
sh "$run" --mode frame "$image" "$core" "$guards/frame"
sh "$run" --mode units "$image" "$core" "$guards/units"
sh "$run" --mode updates "$image" "$core" "$guards/update"
sh "$run" --mode text "$image" "$core" "$guards/text"
```

Library `2b1150f4de4057b829f617219b8e24a08ff7dfcab16d70d21ad49e19c3a84e89`
has two protected constructors, two finalizers, four digest wrappers,
six SHA and schema fixtures, six guarded frame fixtures, eight other
closed Unit fixtures and two guarded Text entries. The streaming proof
covers 21 calls from 12 routines and three guarded updates. Each report
records its own assumptions about private memory and the ABI.

## Full archive

The [package driver](../guard_package.sh) freezes an image and Core pair,
runs all eight families with the reload proof, and replays the
[body inventory](../guard_bodies/README.md) and normal branches.
Makoto checks each branch against its body by routine name and check
address before the driver publishes the archive. On the image above,
33 routines account for 43 normal branch variants. The body inventory
contains 123 body claims and 133 inventory claims.

```sh
sh formal/native/release/guard_package.sh "$image" "$core" "$work/guard-package"
archive=$(jq -er .proof_directory "$work/guard-package/guards.json")
guards="$work/guard-package/$archive"
cmp "$work/guard-package/guards.json" "$guards/guards.json"
```
