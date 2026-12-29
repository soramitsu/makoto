# Linked frame progress

The [native driver](src/main.mkt) assembles the retained function
ranges, resolves public symbols and checks the caller and callee
receipts for [frame proof replay](../frame_paths/README.md). The
[adapter](../frame_seal_progress.sh) gives it private copies of one
library and Core and runs the selected observers and Lean modules.

Run the standalone fixture with a Kamotsu built from this checkout,
jq and shasum.

```sh
sh formal/native/release/frame_progress/test.sh
```

The fixture checks address ordering, raw instruction slices, private
fixture selection, the reader graph, callee digests, header evidence
and the encoder call target. Eleven altered inputs must fail without
partial output. The fixture uses synthetic observations. Run the
[linked commands](../frame_paths/README.md) to replay real evidence.

| Entry | Evidence checked | Published receipt |
| --- | --- | --- |
| `domains` | Closed Unit traces and private slots | `fixture-domains.json` |
| `public` | Header, reader and writer transfers | `domains.json` |
| `open_frame` | [Padding scan](../parse_paths/README.md#frame-reader), header bound and CRC helper | `frame-open-progress.json` |
| `seal_frame` | Writer partition and callee proofs | `frame-seal-progress.json` |
| `write_frame` | Copying writer partition and callee proofs | `frame-write-progress.json` |
| `encoder` | All wrapper offsets and the linked seal proof | `encoder-seal-progress.json` |
| `fixtures` | Closed caller traces and the linked write proof | `frame-fixture-progress.json` |

The [public interpreter](../../frame_trace/README.md), [closed
interpreter](../../frame_closed/README.md) and [instruction
observer](../progress_audit/README.md) produce the inputs independently
of the [Lean source renderer](../frame_paths/src/main.mkt). A reused
SAT archive must match the regenerated formula. Lean and leanchecker
check the modules, and the separate RUP reader replays the proof.
The driver hashes proof files with a streaming reader. Large
refutations do not need to fit the 64 MiB input limit for JSON and
machine code.

The return bounds assume the caller supplies the required Darwin ABI
loans, private stack and normal helper returns. The fixture proofs
add a stable process guard. The driver verifies the selected linked
entries and their dependencies. Package release verification also
requires the corresponding source proofs.
