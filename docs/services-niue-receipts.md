# Typed Niue receipt serialization

The [receipt check](../scripts/check-services-json-receipt.sh) compares the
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

Use a C11 compiler and a [self-hosted seed](../toolchain/README.md#start-without-rust).
Both comparisons accept `--seed PATH` and write reports only to new files.
The typed comparison reads a single historical JSON fixture from a local
Niue Payments repository. Use `--fixture FILE` instead for a standalone copy.
Both routes check the same fixture and corpus digests.
The [test script](../scripts/services-json/test.sh) needs no repository. It
runs the same 150 changes on a made-up receipt and requires that missing,
extra and changed replies, cut inputs and wrong options are refused.

```sh
work=$(mktemp -d)
sh scripts/services-json/test.sh
sh scripts/check-services-json-receipt.sh \
  --niue-payments ../niue-payments --report "$work/typed.json"
sh scripts/check-services-json.sh --report "$work/generic.json"
```

The last command checks the exact [generic writer differences](native-proof-tasks.md#services-frameworks-and-linux-on-2026-12-20).
Add `--require-parity` to require zero differences. This still exits with
status 1 on 266 differences across 146 of 1,259 documents, SHA-256
`dd8db3ff0b93f4edc61bc6deae8437a3e83ca7b01a5f25f2a9cb170115eaca37`.
The generic service model keeps the last value of a repeated key. The
library refuses duplicates by default. This accounts for all 95 extra
refusals each for Kasumi and the audit writer, plus 24 for the receipt
writer. The latter also had 48 range and four floating-number differences.
Typed receipt agreement leaves the strict generic gate open.

## What was compared

The [typed reference](../scripts/services-json/typed_reference.mkt) models
the two Serde declarations in `niue-core/src/validation_fee_browser_receipt.rs`
at Niue Payments revision `d3111b81cc2aa89971a3d8c3c46c50969dfada85`.
It decodes the envelope and payload using Makoto standard library modules,
then writes the payload in sorted order. The fixture is
`niue-core/tests/fixtures/historical/browser-native-fee-authority-signature.json`.
Mutations cover all 22 fields across both objects.

The [generic reference](../scripts/services-json/reference.mkt) models
the literal, receipt and audit writers. The original comparison used
Kasumi revision `ec0e5db0e5dd518a8ec1c07af0ed85ce971c0381` and its vendored
serde_json 1.0.151. The references run independently of the eight
`libraries/serde_json` modules under test. Each complete reference stream
has a pinned SHA-256. The generic report retains the historical
`rust_sha256` key for each differing output to preserve the difference digest.
Both scripts accept `--kasumi PATH` and the generic script accepts
`--niue-payments PATH` to check that the historical commits exist locally.
The self-hosted runs do not compile either service.

The [client](../scripts/services-json/client.mkt) uses the library's parser
and canonical writers. Its [receipt adapter](../scripts/services-json/receipt.mkt)
rejects unknown and repeated keys, requires all fields and uses the library's
string and `u64` readers. The adapter rejects a leading minus, including
`-0`, with `ERR_RANGE`. The reader reports `ERR_FLOAT` for
18,446,744,073,709,551,616, one above `u64::MAX`. The writer receives the
original payload span and enforces the maximum exact integer of
9,007,199,254,740,991. Accepted bytes must match the independent reference
and the payload that the [case generator](../scripts/services-json/receipt_cases.mkt)
writes from the receipt's own text, without a JSON library. Checks cover idempotence, output validity, length,
vector output and the input's canonical spelling.

## Historical checked build

For an additional comparison, pass `--kamotsu PATH` to either script.
It builds a temporary copy of the [checked driver](../libraries/serde_json/conformance/src/main.mkt)
and requires identical client replies. The ordinary seed runs check runtime
behavior only. The proof counts below belong to the earlier qualification.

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
