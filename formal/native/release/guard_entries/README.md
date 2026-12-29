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
edits from a linked release, including 13 rejection cases.

```sh
sh formal/native/release/guard_entries/test.sh
```

For full proof replay, set `image` and `core` to the library and its
Core JSON and use the pinned Lean toolchain. Each mode writes its
report only after Lean and leanchecker have accepted the generated file.

```sh
run=formal/native/release/failure_flow.sh
sh "$run" --mode initial "$image" "$core" "$guards/init"
sh "$run" --mode final "$image" "$core" "$guards/final"
sh "$run" --mode digest "$image" "$core" "$guards/digest"
sh "$run" --mode sha-fixtures "$image" "$core" "$guards/sha_fixtures"
sh "$run" --mode frame "$image" "$core" "$guards/frame"
```

Library `2b1150f4de4057b829f617219b8e24a08ff7dfcab16d70d21ad49e19c3a84e89`
has two protected constructors, two finalizers, four digest wrappers,
six SHA and schema fixtures and six frame fixtures. Each report records
its own assumptions about the private stack, writable regions and ABI.
The remaining three body groups come from [the package driver](../guard_package.py).
[The aggregate proof](../guard_bodies/README.md) requires all eight.
