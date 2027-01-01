# Scalar selection and post-state checks

Run `sh formal/native/reconciliation/scalar_selection/test.sh` with jq,
shasum and Kamotsu on PATH. Supply a frozen binary as an optional
argument. The synthetic CSV includes quoted commas, escaped quotes and
reversed row order. The fixture checks 2,090 projection rows, 127 target
slots, 266 call sites, 1,103 argument positions and 25 refusals.

Every mode checks `profile.json` against the digest in the executable.

* `pool PROFILE CSV` reads the previous projection rows through
  `std::csv_record` and `std::csv_json`. `select PROFILE CSV CALLS`
  orders the symbols, excludes unsupported A64 families, and requires
  the permitted set of calls and an ordinary register write for A32.
  The [call reader](../choice_trials/README.md) supplies the helper lists.
* `readback PROFILE INPUT` compares the freshly read Sail and C terms
  with the pinned programs. Its first line binds each ordinal to both
  source hashes, the CSV row, parameters and canonical program digest.
  Its second line feeds the same ordered programs to the [interpreter](../scalar_eval/README.md)
  and the [Lean printer](../scalar_rows/README.md).
* `ordinals PROFILE INPUT` compares six constructor lists with the
  independently read declarations. `helpers PROFILE INPUT BASE` checks
  the source and generated helper tables and register routes and records
  each set of source digests.
* `edits PROFILE INPUT` generates four changed helper bodies and the
  diagnostic each must trigger. `mismatch PROFILE NAMES STATES INDEX`
  returns one expected first difference and the post-state stream with
  one bit flipped. The [observer](../scalar_samples/README.md) checks
  the exact register, trial, old value and replacement.
* `report PROFILE INPUT` joins the dynamic counts and static call lists
  back to the target names and totals the evidence for publication.

The [shared host](../integrated_proof.sh) invokes these modes with
`--run-scalars`. The [scalar replay guide](../concrete_scalar.md)
lists the authenticated inputs, fresh replay and offline checks.

## Differential verification

The source comparison recovered 127 targets, 831 calls, 266 sites and
1,103 C positions. The previous and current readers matched all 17
archive files on a private fixture. These included the C observer, ordered
requests, post-states, program and register tables, Lean modules and
dependency logs. Both readers refused the fixture under the production
report digest. Seven fresh Lean 4.30.0 modules passed leanchecker and
the audit covered 17 declarations. Ten false claims were rejected.
The Lean evaluators and the independent Makoto interpreter agreed on
all 24,384 post-states.

The reconstructed C source had SHA-256
`24bc355cd812478dd075b63e437a715087d75a0ee6017ee8ddd1b771afcd84e1`.
Its unchanged code matched 24,364 post-states. USAT16 and USAT rejected
the other 20 inputs at the older assertion that requires a positive
saturation width. A separate Clang/GMP fixture restored the pinned Sail
`N > 0` guard at both sites and in `ZeroUnsignedSatQ`. It matched all
24,384 states. Both runs used the existing repaired shift runtime.

For the structural comparison, 122 original C projections matched
directly. Five private fragments accounted for the two stale assertions,
an inlined PC read and two exhaustive logical-operation switches with
explicit match-failure arms. The helper fixture also aligned one local
temporary name for the register mutation. The previous classification
CSV was reconstructed from real signatures, calls and positions with
fixture prior-credit labels. The full signed packet and matching
production model remain necessary for publication. No fixture changes
are applied by the production reader.
