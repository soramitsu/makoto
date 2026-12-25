# Typed Niue receipt serialization

The [receipt check](../scripts/check-services-json-receipt.py) compares the
JSON object format used in Niue Payments' historical browser fee receipt.
On Apple ARM64 the two readers and writers agreed on all 150 cases.

| Outcome | Cases |
| --- | ---: |
| Identical canonical payload bytes | 18 |
| Duplicate field, including escaped spellings | 44 |
| Missing field | 22 |
| Wrong field type | 22 |
| Unknown field | 2 |
| Negative or overflowing unsigned integer | 15 |
| Fractional or exponent spelling in an integer field | 15 |
| Truncated envelope or trailing data | 2 |
| Valid `u64` outside the writer's browser-safe range | 10 |

Of these, 122 failed while reading and 10 at the writer. The check compares
the two stages separately. A writer refusal cannot compensate for accepting an
incorrect object, and allocation or scratch-space failures fail the test.

## Reproduction

Use Python 3.12, Rust 1.94.1, the offline
[reference dependencies](../scripts/services-json-rust/reference.lock), a
frozen release compiler and repositories containing the pinned Git objects.
The two comparisons use temporary exports and write their reports to new files.

```sh
work=$(mktemp -d)
export RUSTUP_TOOLCHAIN=1.94.1 CARGO_BUILD_JOBS=1 KAMOTSU_JOBS=1
python3.12 -IB scripts/services-json-rust/test_receipt.py
python3.12 -IB scripts/services-json-rust/test_reference.py
python3.12 -IB scripts/check-services-json-receipt.py \
  --kasumi ../kasumi --niue-payments ../niue-payments \
  --kamotsu target/release/kamotsu --report "$work/typed.json"
python3.12 -IB scripts/check-services-json-rust.py --require-parity \
  --kasumi ../kasumi --niue-payments ../niue-payments \
  --kamotsu target/release/kamotsu --report "$work/generic.json"
```

The final command is the separate, strict [generic writer comparison](native-proof-tasks.md#services-frameworks-and-linux-on-2026-12-20).
It still exits unsuccessfully on 266 differences across 146 of 1,259 documents.
The frozen rerun reproduced the same differences, SHA-256
`dd8db3ff0b93f4edc61bc6deae8437a3e83ca7b01a5f25f2a9cb170115eaca37`.
A generic `serde_json::Value` can collapse duplicate keys before the
writer sees them. Makoto still refuses duplicate keys by default. They
account for all 95 extra refusals each for Kasumi and the audit writer,
plus 24 for the receipt writer. The latter also had 48 range and four
floating-number differences. A typed receipt has a different input domain.
Its result leaves the strict gate, the generic corpus and the pinned
disagreements unchanged.

## What was compared

At Niue Payments revision `d3111b81cc2aa89971a3d8c3c46c50969dfada85`
the check reads the following from Git without changing the checkout.

- `niue-core/src/validation_fee_browser_receipt.rs` supplies both
  `BrowserFeeVerificationReceiptV1` and `BrowserFeeVerificationPayloadV1`,
  their Serde attributes and the `canonical_json` implementation.
- `niue-core/tests/fixtures/historical/browser-native-fee-authority-signature.json`
  supplies the original document. Its SHA-256 and the length-prefixed
  corpus hash are pinned. Mutations cover all 22 fields across both objects.

The [Rust driver](../scripts/services-json-rust/receipt.rs) uses
`serde_json::from_slice::<BrowserFeeVerificationReceiptV1>` and
`canonical_json(&receipt.payload)`. It uses the same vendored serde_json
1.0.151 from Kasumi revision `ec0e5db0e5dd518a8ec1c07af0ed85ce971c0381`
as the generic comparison. The optional Cargo feature activates Serde's
derive macros for the typed reader.

The [Makoto adapter](../scripts/services-json-rust/receipt.mkt) is added to
a disposable copy of the [checked driver](../libraries/serde_json/conformance/src/main.mkt).
It rejects unknown and repeated keys, requires all fields and uses the
library's string and `u64` readers. The driver rejects a leading minus,
including `-0`, with `ERR_RANGE` before calling the reader. The
`u64` reader reports `ERR_FLOAT` for 18,446,744,073,709,551,616, one above
`u64::MAX`. The receipt writer receives the original payload span and
enforces the maximum exact integer of 9,007,199,254,740,991.
Successful output must match Rust and an independent Python encoding
byte for byte. The writer checks cover idempotence, output validity,
length, vector output and the input's canonical spelling.

The [frozen compiler built with Rust 1.94.1](services-native-examples.md#apple-arm64-qualification)
replayed 2,517 obligations for this driver under `makoto-linear/4`
with the evidence cache disabled. Its checked stage S0 executable matched
the two earlier exports built with the Rust 1.97.1 compiler. All three
were 85,896 bytes with SHA-256
`d72641f304810575f66a63cebc611265158ee1b99f0fedf50f006e1b4ca12058`.
All 150 per-input results matched the earlier report. Only the hash of
`kamotsu` itself changed in the report.

The comparison covers serialization of JSON objects on the measured
inputs. It leaves signature validation, business rules, endpoint dispatch
and deployed-service behavior outside the experiment.
