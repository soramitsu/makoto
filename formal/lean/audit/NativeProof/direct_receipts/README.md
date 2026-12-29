# Signed direct receipts

Run `bash formal/lean/audit/NativeProof/direct_branch_receipt.sh --help` for the release inputs. Use the matching verifier, the signed source closure, the Rust test harness and the audited kernel observer. The launcher checks the original release and regenerates the statements of every obligation before extracting the selected direct graph. Makoto checks its columns, supported premises, evidence identity and every original row. Lean and leanchecker replay the generated proof against the pinned Core and original definitions. `--save-proof` copies the checked branch module.

`bash formal/lean/audit/NativeProof/direct_receipts/test.sh` compares a generated module with its reference hash and tries nine mutations. The fixture retains the source projection, the matching graph and evidence, and a reduced manifest for one site. This fast reader test omits full release verification and Lean replay.

The launchers build temporary packages with `KAMOTSU` (default `kamotsu`). To use previously qualified binaries, set `DIRECT_RECEIPTS`, `RECEIPT_IDENTITY` and `KERNEL_MODEL` to absolute executable paths.

## Propositional closures

Run `bash formal/lean/audit/NativeProof/direct_closure.sh --controls` to test ten small graphs, including modus ponens, the false converse, and a contradictory premise set. For a signed release supply `--package PATH --archive FILE` and optionally `--inventory FILE`. The launcher accepts `--harness FILE`, `--runner FILE`, `--lean-path DIR` and `--lean-bin DIR`. Without prebuilt observers it invokes the corresponding locked offline Cargo targets.

The solver proposes retained source roots. It handles direct implications first and then uses a Tseitin encoding and bounded search. Exhaustion leaves the check incomplete. Lean checks each proposed implication against the source, with mutations to the original claim and serialized bytes. The ordinary replay evaluates the pinned matrix widths and proves a conditional Core result. Add `--prove-widths` to discharge that condition by kernel reduction at every measured width. `--width-cache DIR` reuses matching compiled width modules only after running leanchecker. The inventory is published after all batches and refusals pass.

## Base transfers

Use `bash formal/lean/audit/NativeProof/direct_closure_base.sh --package PATH --from-archive FILE --to-archive FILE --harness FILE` on two verified releases with identical source obligations. Add `--save-prefix-proof FILE` to retain the checked Lean module. The audit authenticates the same statements under each release's own toolchain, compares each direct graph, and requires the complete evidence suffix after the leading base member to be byte-identical. The transfer proof assumes the first archive's closure checks.

The fast fixtures retain four original fallback projections and their changed identities, and a separate three-obligation base transfer. They omit unrelated source declarations and obligations. Use the full commands above for identity checks and Lean replay.

## Single-branch row proofs

Run `bash formal/lean/audit/NativeProof/direct_row_receipts.sh --package PATH --archive FILE --harness FILE --shape pair`, then repeat with `--shape sum`. Each shape selects a single-branch matrix with at least two nonzero multipliers. The pair shape selects precisely two unit multipliers. The sum shape covers the other weights. A row must follow from an original signed premise, a sequence length or the denied claim. Each generated Lean proof independently checks the full row and the signed receipt. Add `--inventory FILE` to save the verified obligation IDs in order.

The reduced row fixture exercises both shapes, including a non-unit weight, an implicit sequence length and a sequence update. Its expected module hashes and ordered IDs come from the original independent proof writer.
