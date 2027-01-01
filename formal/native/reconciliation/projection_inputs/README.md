# Projection probe inputs

The three probe launchers start with a private snapshot of the five
[measured files](../capture_rows/src/probe.mkt). The [source reader](src/source.mkt)
lists the eight source digests behind each archived report. It extracts the
slow checked loop directly from the original self-check, before the matched
and deferred variants were applied. The optimized loop and its independent
reference therefore remain separate. The variants, the bounded caller and
the observers were Rust programs. They are retired, and their pinned digests
identify them. The benchmark uses the same reader.

* [Bounded caller](../boundary_probe.sh) runs the Makoto caller, compares
  every live column byte and refuses each reservation. The allocation
  observer has an [independent 52-case model](../boundary_words/src/allocation.mkt).
* [Bridge probe](../bridge_probe.sh) resolves the measured adapter call to
  the kernel before normalizing its displacement. The
  [driver's observer](../../../../crates/makoto-cgen/benchmarks/reconciliation/driver/observer.c)
  runs the [case generator's](../bridge_calls/src/model.mkt) inputs.
* [Lifetime probe](../lifetime_probe.sh) keeps the digest of the archived
  instrumented destructor. The driver's observer and the
  [event model](../lifetime_events/src/observer.mkt) predict the release
  sequence independently.

A fresh run must reproduce the archived transcript with the pinned kernel
object. It writes a [short record](../measured_sources.sh) instead of a
copy of the archived report. The archive commands compare canonical
reports and independently reconstruct the transcripts. A successful
offline comparison cannot establish fresh compiler or allocator behavior.

From the repository root, run the following local checks without an archive.

```sh
audit=formal/native/reconciliation
sh "$audit/projection_inputs/test.sh"
sh "$audit/boundary_words/test.sh"
sh "$audit/bridge_calls/test.sh"
sh "$audit/lifetime_events/test.sh"
```

The full [relink](../README.md#relinked-bounded-caller),
[bridge](../README.md#compiled-observation) and
[destruction](../README.md#reproducing-the-destruction-checks)
commands require the matching study inputs.
