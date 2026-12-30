# Norito release qualification

Run the [release verifier](../verify.sh) on Darwin ARM64. Use the
compiler, source verifier, package and linked libraries that correspond to
the archived release. The local proof observers use a current Kamotsu.

```sh
sh formal/native/release/verify.sh --package "$package" \
  --compiler "$compiler" --kamotsu "$verifier" \
  --ofuda "$ofuda" --artifact "$artifact" --image "$candidate" \
  --policy "$policy" --reviews "$reviews" --require-entries --out "$out"
sh formal/native/release/qualification/test.sh
```

`--image` adds a byte-for-byte comparison with a supplied release
candidate. `--policy` and `--reviews` must be supplied together when
required by the archived verifier. Run the script with `--help` for the
individual effect, scalar, encoder, call-graph and A2 replay options.

The [Makoto checker](src/main.mkt) has three stages.

* `prepare` binds the signed source, canonical artifact, emitted Core and
  linked image. It rejects capabilities and checks the input digests of
  any prior effect receipt.
* `groups` checks the identities of all seven A2 summaries. Only the
  scalar, width and padding families contribute complete return rows.
  The generated entry adapter has its own proof.
* `report` checks the graph against reachable instruction counts in the
  Flow report, checks scalar and encoder identities, compares the CRC
  definitions, counts normal-return entries and reports missing callees
  and helpers. It also compares the [source inventories](../../proof_sources/)
  recorded before and after the run. `--require-entries` turns remaining
  Core entries into a refusal.

The host invokes the independent source verifier, Flow and call-graph
replays, Saniwa, CRC audits and [effect observers](../normal_effects.sh).
The effect and counterexample observers still use Python. Their
`--release-observers` bridge consumes the checked A2 group rows and returns
the observations to the Makoto checker. A successful run publishes
`release.json` together with the named proof directory. The release
report tracks normal-return evidence on the stated input domains and
leaves whole-package functional refinement open.

The standalone test uses controlled observations. It exercises partial
coverage, repeated callees and imports, changed bundle identities,
invalid source and control-flow reports and missing helper proofs.
It does not regenerate any proof evidence.
