# Projection probe inputs

The three probe launchers start with a private snapshot of the five
[measured files](../capture_rows/src/probe.mkt). The [source preparer](src/source.mkt)
checks each transformation of the comparison loop and writes eight files
into a new build directory. It extracts the slow checked loop directly
from the original self-check, before the matched and deferred variants
are applied. The optimized loop and its independent Rust reference
therefore remain separate. The benchmark uses the same preparer.

* [Bounded relink](../boundary_probe.sh) checks the exercise output,
  forces all eight reservation errors, and compares every live column
  byte. The allocation observer has a separate entry point and an
  [independent 52-case model](../boundary_words/src/allocation.mkt).
* [Bridge probe](../bridge_probe.sh) resolves the adapter call to the
  kernel and the observer call to the adapter before normalizing their
  displacements. Both measured bodies must agree byte for byte with
  the fresh link. The [observer](../bridge_probe.rs) runs the
  [case generator's](../bridge_calls/src/model.mkt) inputs.
* [Lifetime probe](../lifetime_probe.sh) pins a separate instrumented
  destructor. The Rust allocator observer and the
  [event model](../lifetime_events/src/observer.mkt) predict the release
  sequence independently.

Only a newly compiled probe runs. The archive commands compare canonical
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
