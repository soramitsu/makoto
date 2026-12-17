# Checking a Windows translation

The [release generator](core_link.py) emits a `*_validated` theorem for
each of the ten console packages on each target. Both proof drivers require
the original entry correspondence and the new theorem to pass Lean and
`leanchecker`. The [archive check](compare_targets.py) reconstructs these
declarations and compares the original Core bytes between targets.

[CoreBytes](CoreBytes.lean) proves that two successful serializations to
the same packed bytes recover the same JSON tree, even at different depth
bounds. The proof reads each encoded subtree with its remaining suffix.
It covers all fields, including spans and erased specifications. The
recovery function is only a proof device. Acceptance always requires
exact reserialization, including the length, followed by successful
projection into the selected Core fragment.

## Translation validators

* [Source.checkTranslation](SourceRefinement.lean) checks every byte
  string up to the claimed read count. It compares the source status,
  heap and unread input with a completed machine execution. For a
  positive count it also requires a different observation after changing
  the last event to a read error. An execution on any shorter tape would
  extend unchanged to both observations. Exhaustion never proves that a
  tape blocks. The prefix theorem extends these finite checks to all
  finite input strings. The `workspace` release reduces the Boolean
  check directly. The `octet` and `pair` proofs use the same prefix theorem
  with symbolic coverage of the one- and two-read cases.
* [Writer.checkTranslation](WriterRefinement.lean) checks projected
  execution, a zero exit status and the concatenated output. It checks
  the initial machine frame and closure of the supplied graph under
  write replies. The seven writer releases share their checked range
  proofs with this validator. The soundness theorem applies to any
  accepted graph, regardless of its producer.

Two validations of the same Core in the same fragment give equal
observations on every normal input prefix with a common event encoding,
or on any two successful write schedules. Arbitrary failed schedules
require equal chunk lengths and a common schedule. The proof derives
the chunk bytes from the unique source output. The
[writer controls](CoreWriterTests.lean) show why moving one boundary
can change which bytes survive a failed write.

With the pinned Lean tools on the path, run these checks from this directory.

```sh
python3 -B -m unittest core_link_tests compare_tests refine_tests
```

The validators assume the admitted Core, fragment semantics and Windows
machine model described in the [entry audit](README.md). A successful
validation covers the particular translation. Completeness for arbitrary
compiler output, other Core constructs, and physical CPU and OS behavior
remain open.
