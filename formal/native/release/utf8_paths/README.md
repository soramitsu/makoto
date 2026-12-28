# Linked UTF-8 scanner checks

Run the fixture with a Kamotsu built from this checkout and the repository
Lean toolchain on PATH.

    UTF8_CHECK_LEAN=1 sh formal/native/release/utf8_paths/test.sh

The fixture uses the 2,810-obligation Norito source built with Makoto
revision 3c40b9a8. `words.hex` is the private scanner body. The two JSON
files preserve the relevant Core clauses and numeric specification IDs,
omitting source locations, type annotations and unrelated declarations.

* `validators` checks the result clauses of both public validators.
  `words` checks both private bounds and the call to the scan predicate
  with initial history zero. It reruns two changed source terms and
  emits the four changed words for independent execution.
* `samples` specifies the scalar cutpoints, live registers and inputs.
  The [shared host](../utf8_result.py) executes each group for every
  possible byte using the [independent interpreter](../../utf8.py).
* `rows` checks the cursor and remaining count, compares all three
  continuation lengths, and renders the observed intervals and SIMD
  tables as Lean. The 17,664 scalar observations include 3,840 lead
  bytes, 13,056 second bytes and 768 continuation cases.

Each line in `observations.txt` gives a repeat count and hexadecimal
bytes. A third column supplies an incrementing final register byte.
The fixture compares the original sample inputs, control edits and Lean
source. The optional Lean step checks the standalone table definitions.

To check the public proof and its private scanner dependency with a
matching signed archive, use the [release instructions](../../README.md)
to prepare the inputs, then run from the repository root.

    python3 -B formal/native/release/utf8_result.py "$inputs" "$out/public"
    python3 -B formal/native/release/utf8_result.py --words "$out/public" "$out/words"

The second invocation uses the completed public proof directory, checks
the private scanner against the same image and Core, and runs the four
machine edits through the independent evaluator. Its receipt includes
the source fingerprints for the host, interpreter, checker and Lean module.
