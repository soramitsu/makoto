# Reviewing a Makoto specification

A proof answers the question asked by the contract. A reviewer still has to decide
whether that question describes the intended behavior. These commands are available
in a source build from this checkout.

## Compare a candidate with the approved version

Run `kamotsu --package approved review` on a checkout that a reviewer has
examined. Store its `sha256:…` value with the review decision, outside the
candidate's control. Supply that value as `APPROVED_REVIEW` in the following commands.

```sh
kamotsu --package candidate check --expect-review "$APPROVED_REVIEW"
kamotsu compat --from approved --to candidate
kamotsu --package candidate proof-coverage --report candidate-goals.json
```

The pin covers the entire sealed specification and the package policies described
below. An implementation-only repair can keep the pin. A spec edit, including a
comment or formatting change, needs a fresh review. Generating a new pin from the
candidate in the same job defeats this control. A compatible specification change
can also need review. Use `compat` to assess its direction. Exit 0 means compatible,
1 can indicate a certified break or an input error, and 3 means inconclusive.
Inspect the `compat` record and diagnostics to distinguish them.

For example, `transfer` permits moving an account's entire balance. Replacing
`from < amount` with `from <= amount` rejects that case. The original contract
catches this. Changing its success condition from `>=` to `>` as well leaves
28/28 obligations proved with exactly the same IDs. **24 goal digests change.**
Compatibility reports the old clause and a concrete outcome with both balances
and the amount zero. Returning false there violates the old clause. The outcome
is a witness to a difference in specifications. For a requirement on actual
execution, also test the boundary with an assertion in a `#[test]` function.

With `--message-format json`, a successful `check` reports `review_digest`
(null when the package has no reviewable interface). The `compat` record includes
`interface_changes` and, for supported semantic breaks, a `counterexample` with
the roles and names of its values. `proof-coverage` records the regenerated
`goal_digest` beside each ID, including open goals, and counts the accepted rules
in `translation_counts`. The `evidence_profile` field identifies each replayed
certificate's interpretation. Compare the base and source identities too. A goal can
refer to a changed definition. Coverage alone cannot authorize release.

## Enforce signed review on release and verification

**Every ordinary release and independent verification requires at least one
signature.** The largest of one, the package's `review_attestations`, each
dependency's threshold and the operator's threshold wins. This also applies
to locked rebuilds and to packages that omit the setting. Keep the policy
and keys under the operator's control. A package cannot choose trusted keys.
For a larger quorum, put its minimum in the external policy.

```toml
[specification]
review_attestations = 1
reviewers = ["ed25519:<64 lowercase hex digits of the trusted raw public key>"]
```

A reviewer checks the actual spec files and dependencies, then exports the exact
bytes from that checkout to a fresh file. Review uses the loaded source snapshot.
It neither proves the program nor establishes that anyone has read the spec.

```sh
kamotsu --package approved review --write payload.json
```

For an Ed25519 key held by the reviewer, a detached signature can be created with
OpenSSL supporting Ed25519. Keep the private key outside the build and any agent
workspace. Provision its public key independently in the verifier policy above.

```sh
mkdir -p approvals
pub=$(openssl pkey -in "$REVIEW_KEY" -pubout -outform DER | tail -c 32 | od -An -tx1 | tr -d ' \n')
openssl pkeyutl -sign -rawin -inkey "$REVIEW_KEY" -in payload.json -out "approvals/$pub.sig"
```

Each signature covers the **exact canonical file bytes**, without a trailing
newline. The filename is the public key's hex portion followed by `.sig`.
The compiler only reads detached signatures. Supply the same operator policy
and signatures to each independent check, including a locked rebuild.

```sh
kamotsu --package candidate build --release --policy verifier.toml --reviews approvals
kamotsu --package candidate verify "$OFUDA" "$ARTIFACT" --policy verifier.toml --reviews approvals
kamotsu --package candidate build --release --locked --policy verifier.toml --reviews approvals
```

Use the actual paths printed at release for `OFUDA` and `ARTIFACT`.
`--expect-review` is also accepted by single-package `review`, `build` and `verify`.
A pin cannot satisfy a signature requirement. A positive threshold requires a
trusted key list and enough distinct valid signatures. Unknown files contribute
nothing. A malformed or stale signature supplied for a trusted key causes refusal
even if other keys suffice. A successful `review-verified` record only reports that
step. Require the whole command to succeed. Distribute the signatures separately
from the Ofuda. An operator who only sees the artifact cannot infer a builder's
external review requirement.

For `build --workspace --release`, supply one trusted `--policy FILE` and
`--reviews DIR`. Store each member's signatures in
`DIR/<review digest hex>/<public key hex>.sig`. Both names use 64 lowercase
hexadecimal digits without a prefix. Use the corresponding subdirectory
as `--reviews` when verifying a member separately.

### Local rehearsals

For a fixture with no signed review, explicitly pass `--unreviewed` to each
`build --release` and `verify`. A policy requiring even one signature forbids
this mode, as does supplying `--reviews`. Rehearsals emit `review-unreviewed`
and mark the final successful JSON record with `"reviewed": false`. They
still require the source proofs, examples, policy checks and artifact checks.
Approval is detached. A verifier checks its own signatures regardless of
whether the builder performed a rehearsal. A private-only starter has no
subject to approve until it defines a sealed public function.

## Signed subject

The domain tag inside the canonical JSON is `makoto.specification-review.v1`.
The subject includes the package name, kind, edition, language, ordered module
interface digests, effective package policy digest and granted capabilities.
It includes the linked packages' names, module ownership, policy digests and
grants. A module's interface includes its transitive spec imports. At least one
public non-test executable declaration is required. Every such declaration,
including a generic template with no instance in this build, needs a spec file.
A comment-only spec cannot qualify a package by itself.

The pin is SHA-256 of `makoto.review.v1`, a zero byte and the payload.
A reviewer approves this subject across package versions and tool builds.
The artifact, private implementation, proof terms and toolchain have separate
identities. Use the source lock, build plan and Ofuda checks for those.
Independence of reviewers from submitters and the custody of signing keys are
organizational responsibilities.

## Measure the cost of a repair

```sh
python3 -B scripts/check-contracts.py
python3 -B scripts/check-contracts.py --release
python3 -B scripts/check-contracts.py --baseline approved --attempt try-1 --attempt try-2
```

The first command runs a deterministic two-edit control on disposable copies
of `examples/transfer`. It fails if ordinary checking misses the implementation
error or the review gate misses the coordinated edit. The second also times
release and independent verification of the original and the passing candidate.
It requires both default commands to refuse unsigned input, then runs both
with `--unreviewed` in disposable copies. It requires native release
tools. The third measures ordered candidate snapshots of a standalone package. Each directory represents
one submitted attempt. The report includes first and repeated check time,
diagnostic codes, reopened, added, removed and changed goals, compatibility
and review refusals. It drops build locks in the copies. Use a native manifest
or an unlocked default, and keep the compiler version and host fixed when
comparing runs. `--human-review-seconds` accepts a separately timed observation.
Missing human time is null. The scripted control measures tool behavior and
does not estimate agent or human productivity.
