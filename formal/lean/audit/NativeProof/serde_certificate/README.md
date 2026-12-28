# Certificate serialization audit

Run from the repository root with a matching Kamotsu and the locked Rust
dependencies available offline.

```sh
bash formal/lean/audit/NativeProof/serde_certificate.sh --mutations
```

The driver builds the [schema](../evidence_schema), [decoder](../evidence_decoder)
and serializer observers in temporary packages. Set `KAMOTSU` to select the
compiler or `EVIDENCE_SCHEMA`, `EVIDENCE_DECODER` and `SERDE_CERTIFICATE` to
select corresponding prebuilt observers. Omit `--mutations` for the baseline
checks. Add `--write` to regenerate [the Lean definitions](../SerdeCertificateSource.lean)
after a deliberate source change, then rerun [the proof](../SerdeCertificate.lean).

The Makoto observer checks the [reviewed versions](locks.json) against Cargo
artifacts and builds a Rust unit from the actual declarations. Only the
`-Zunpretty=expanded` step sets `RUSTC_BOOTSTRAP=1`. The audit checks each
derived Serialize implementation and compares the compiled encoder with
an independent [Makoto encoder](src/runtime.mkt). The selectors, steps and
fields come from the source schema. The observer still requires review
when the expansion shape or locked versions change.

The migration matched 51 selector, 18 step and 10 field serializers. The
29 compiled cases cover all 65,536 signed 16-bit values and the byte cap.
Input bytes (3,245,640) and expected bytes (2,196,113) matched the original
driver. The [seven altered expansions](derived.json) were rejected. Of the
[six source changes](source-edits.json), the changed signedness produced
different Lean definitions, and the cap and four canonical writer changes
were rejected. Additional differential checks agreed on 16 accepted and
16 rejected expansions and 4 accepted and 16 rejected dependency records.

All 653 examples and tests agreed between interpreter and native execution.
The unreviewed native release passed independent verification of 3,172
obligations. Its locked rebuild reproduced the artifact and Ofuda exactly.
