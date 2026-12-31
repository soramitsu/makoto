# A32 wiring

The [A32 host](../integrated_proof.py) uses `--run-a32` to pass separate Sail and C observations
to the [Makoto generator](src/main.mkt). The program mode folds each
33-selector word from the most significant digit to the least. A leading
one distinguishes a valid result with only zero selectors from rejection.
It emits both trees for each target and the ordered decoder tickets.

The [integrated host](../integrated_proof.py) repeats the observations.
The bind mode reconstructs the two banks independently by summing the
low-to-high selectors with powers of 64, then adds the leading bit. Each
bank must occur exactly once in the archived Lean module before the
generator emits the [arithmetic shift proof](IntegratedBank.lean.in).

Run the synthetic comparisons with jq, shasum and matching Kamotsu and
makotoc binaries from the repository root.

~~~sh
sh formal/native/reconciliation/wire_tables/test.sh
~~~

The two module hashes come from the original generators. The inputs cover
the five shift kinds, valid all-zero words, rejected shifts, nested
branches, expressions, events and all 146 call positions. Negative
controls include missing and duplicate terms, altered selectors, missing
targets and a changed path constructor. The fixture checks source
construction. The [full proof](../integrated_proof.md) needs the signed
packet, the original Lean modules and the specified compiler tools.
