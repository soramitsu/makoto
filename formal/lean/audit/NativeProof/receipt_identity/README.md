# Native receipt and statement audits

S1 consumers use the same Makoto executable for their archived releases.
`domain OFUDA PRELUDE INVENTORY` adds the prelude and definitions digests
to the ordered goals and replay base emitted by `derive`. The `count` mode
takes the same inputs as `receipt` and returns the number of checked
evidence objects. `canonical JSON` emits compact sorted UTF-8. `tag KIND
FILE` frames the exact bytes for the named domain. `key DIGEST` and
`lean-key DIGEST` decode the filename and Lean byte list respectively.

From `formal/lean`, after building the NativeProof modules, run these checks.

```sh
lake env bash audit/NativeProof/receipt_identity.sh --controls
bash audit/NativeProof/statement_syntax.sh --controls
lake env bash audit/NativeProof/receipt_identity/test.sh
```

For a specific release, use its exact source closure, including linked
libraries, and a matching Kamotsu library test executable. Omit
`--harness` to select the test from this checkout with Cargo.

```sh
bash audit/NativeProof/receipt_identity.sh --package "$package" --ofuda "$archive" --harness "$harness"
bash audit/NativeProof/statement_syntax.sh --package "$package" --ofuda "$archive" --harness "$harness"
bash audit/NativeProof/statement_term_replay.sh --package "$package" --ofuda "$archive" --harness "$harness"
```

Each wrapper builds a temporary copy of the Makoto package unless
`RECEIPT_IDENTITY` points to a previously built executable. Supply
`--lean-path DIR` to the printer checks for a separate set of compiled
modules. The generated model can also run with `--lean FILE`.

## Evidence and scope

The rules-1 and rules-2 identity check regenerates the UTF-8 statement
digests and ordered replay base, then checks each evidence file's address,
profile, original goal and base. `Frames.lean.in` computes the input bytes
to compare with Makoto before hashing. The controls also construct an
independent synthetic release with a general JSON writer, exercise all 28
specialized profiles and reject 305 changed inputs. Changes to a receipt
are re-addressed so its internal identity is checked.

The statement observer exports ordered declarations, premises and claims.
Only those inputs go to Lean. Makoto compares the returned statements and
binder names and submits the reconstructed inventory to the same identity
checker. The generated printer run additionally checks syntax round trips,
the independent printer's fuel bound and the final counters below 2^32.

`statement_term_replay.sh --inventory FILE` accepts a stored statement
observer inventory and may be repeated. This mode checks printer agreement
only. Release binding requires the package and Ofuda. Proof validity
requires source verification with the corresponding Kamotsu verifier.

## Closed-test receipts

For rules 3, run the following command. Repeat `--ofuda` for each release.

```sh
bash audit/NativeProof/closed_test_receipt.sh --controls --ofuda "$archive"
```

The checker validates canonical wire bytes, release framing and the
separate modular and closed-test routes. It checks direct assertion
sites, step limits and aggregate visits within each test. The synthetic
release in `closed.json` uses its own short prelude so its recorded goal,
base and evidence hashes remain fixed. Actual releases use the shipped
prelude. The controls reject 70 changed inputs and require a re-addressed,
plausible visit count to pass. Source replay establishes which visits
actually took place.

The direct closure controls run `receipt_identity derive MANIFEST PRELUDE INVENTORY` to compute candidate goal digests and the replay base for changed statements. The inventory has a definitions string and an ordered statements array of name and text pairs. The manifest contributes the toolchain and rule version. This command computes identities only. Use `receipt` for comparisons with the signed obligations and evidence bytes.
