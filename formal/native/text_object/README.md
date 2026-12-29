# Linked Text objects

From the repository root with the pinned Lean dependencies built, run

```sh
sh formal/native/text_object.sh "$checked" "$core" --output "$out"
sh formal/native/text_object.sh "$release" "$core" --release --output "$out"
TEXT_CHECK_LEAN=1 sh formal/native/text_object/test.sh
sh formal/native/release/controls.sh text_object "$checked" "$core"
sh formal/native/release/controls.sh text_object "$release" "$core" --release
```

The driver snapshots the image and Core. It first runs the independent
[UTF-8 interpreter](../utf8.sh) and [slice lift](../text_copy.sh). The
[selection](core.json) identifies the two methods and the qualified
`text::Text` structure. The pinned Core digest uses the same
`{"fns":[...],"type":...}` fragment as the independent source check.

For `text::empty`, the observer binds the Darwin stack probe, stack
guard and import stubs. It decodes the initial negative loop counter,
stride and four vector offsets. The [byte range checker](../../../std/byte_ranges.spec.mkt)
marks each store across all iterations and the seven final stores.
Every byte must be covered exactly once. The guard stays outside the
scratch range. Under the stable guard assumption the failure call is
checked but unreachable, leaving 53 reached instructions.

The checked `text::assign` reaches 34 instructions and calls the validated
slice copier. The optimized layout reaches 40 instructions, including the
distance test and direct copy stub. Both call the linked UTF-8 validator.
The [Lean model](../TextObject.lean) proves the initialized range and the
assignment equation for disjoint caller loans. The driver compiles
`TextCopy`, `TextObject` and `TextObjectCandidate` and runs `leanchecker`.

The [checked fixture](checked.json) comes from a local build that kept the
slice copy out of line. The [optimized fixture](optimized.json) captures
the signed 2b1150 layout. Each retains the selected methods, callee
addresses and linkage records. The fixture test checks the common Lean
source, 16 checked and 18 optimized instruction edits, and seven binding
and store changes per layout. It accepts an optional prebuilt executable.
With `TEXT_CHECK_LEAN=1` it also replays the common proof. These focused
tests do not establish either dependency. For example, the older signed
layout reproduces the object proof but fails the optimized UTF-8 lift.
