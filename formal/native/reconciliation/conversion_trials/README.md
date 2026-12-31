# Machine integer conversion trials

Build Kamotsu from this checkout. The default test compares the full
streams, report and generated Lean source with digests from the original
independent calculation. Add the two environment variables to execute
the observer with local GMP and check all four Lean modules with Lean
and leanchecker.

    sh formal/native/reconciliation/conversion_trials/test.sh
    CONVERSION_GMP=/path/to/gmp CONVERSION_CHECK_LEAN=1 \
        sh formal/native/reconciliation/conversion_trials/test.sh

The fixture covers all twelve interval operators, wide intermediate
bounds, and both limits of the signed 64-bit range. Its 148 different
endpoints yield 792 in-range and nine out-of-range cases. It uses a
minimal header and synthetic inputs. The [linked release](../effect-ranges.md)
has different endpoints and needs the pinned Sail library and Arm object.

The [Makoto program](src/main.mkt) accepts the following modes. The first
file always contains an array of interval trees. A leaf contains the tag
`leaf` and two integers. Every other node contains an operator name and
two child expressions. Invalid trees and exhausted depth fail without
publishing partial output.

* `trials PATTERNS` evaluates the trees with arbitrary precision. It
  sorts and deduplicates both endpoints, both signs of powers of two
  through 2^64 and all their neighbors. A JSON header gives the length
  of the decimal input stream and counts of endpoints, normal results
  and refusals. The input and answer streams follow that line.
* `check PATTERNS SAIL_C SAIL_H CONVERSIONS` checks both conversion bodies
  and the header declarations before generating the same streams.
* `report PATTERNS IDS DRIVER` renders the canonical report from the
  Arm object, executable, library and parent identities. It hashes the
  regenerated streams and the exact C driver bytes.
* `lean PATTERNS PRELUDE CONCLUSION` emits the independent Lean checks
  in batches of 24. The host submits the source with the range proof.

The [graph host](../effect_graph.sh) authenticates the parents with `--conversion`,
invokes the model toolchain and checks the complete archive. The
[observer](trial.c.in) compares GMP's range predicate against the
conversion round trip, including the negative cases.
