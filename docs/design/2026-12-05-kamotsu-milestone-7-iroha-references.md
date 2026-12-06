# Kamotsu milestone 7: declared references on the Iroha libraries

**Design record · 5 December 2026**

Milestone 7 of the [Kamotsu design](kamotsu-package-management.md) asks that the declared-reference and edge-visibility rules (R14) be measured on Iroha before any package is held to them, and that the manifests gain the edges the measurement finds missing. This record holds the measurement, the manifest changes it leads to and the measurement after them. The library repositories were not changed. The changes below are proposals for their owners.

## What was measured

The 76 library checkouts under `libraries/` were frozen with `git archive` at the commit each had checked out on 5 December 2026. Uncommitted work in a checkout is not part of the measurement; `norito` had some. The commits are listed at the end.

The compiler was a release build of commit `4645f34` on `kamotsu/milestone-7`. The command was `kamotsu --message-format json --package ROOT check --strict-dependencies`, run for 14 roots whose graphs together reach all 76 packages and 171 dependency declarations: `adler2`, `crc32fast`, `hkdf`, `iroha`, `iroha_core`, `iroha_core_zk`, `iroha_observer_store`, `iroha_p2p`, `ivm`, `kaigi_zk`, `memchr`, `percent_encoding`, `tempfile` and `unicode_ident`. Each run was stopped after the measurement summary, so the proofs of the roots were not replayed. A finding is counted once, by rule, referring package, module and target package, however many roots reach it.

The three measurements below were repeated with a release build of commit `61f564c`, the head of the milestone. Each gave the same list of findings, item for item.

## Result

| | Packages | Undeclared references (`K0008`) | Private exposures (`K0009`) |
| --- | --- | --- | --- |
| As frozen | 72 measured, 4 not measured | 2 | 83, on 38 edges of 19 packages |
| With the two missing edges | 72 measured, 4 not measured | 0 | 83 |
| With strict manifests and public edges | 72 measured, 4 not measured | 0 | 0 |

**Undeclared references.** Two packages name a module of a package they do not declare. Each compiles today only because another dependency links the owner.

| Package | Reference | Linked today through |
| --- | --- | --- |
| `iroha` | `quantity::zero` of `iroha_primitives`, first at `src/asset_query.mkt:176:59`, 3 occurrences in module `asset_query` | `iroha → iroha_data_model → iroha_primitives` |
| `iroha_core` | `use byteorder::Endian;` at `src/kura.mkt:2:1`, 3 occurrences in module `kura` | `iroha_core → bytes → byteorder` |

**Private exposures.** In 19 packages a dependency owns something in the public surface: a parameter or result type, a field, a contract, or a definition those reach. The number after each target is the number of modules of the package with a finding for it.

| Package | Dependencies in its public surface |
| --- | --- |
| `bytes` | `byteorder` (1) |
| `chacha20poly1305` | `aead` (1) |
| `ghash` | `polyval` (1) |
| `hmac` | `sha2` (1) |
| `iroha` | `iroha_data_model` (1), `iroha_primitives` (1), `norito` (5), `tungstenite` (1) |
| `iroha_core` | `iroha_data_model` (2), `iroha_executor_data_model` (1), `iroha_primitives` (3), `iroha_sccp` (1), `norito` (5) |
| `iroha_core_zk` | `iroha_pasta` (1), `norito` (2) |
| `iroha_data_model` | `blake2` (3), `iroha_crypto` (1), `iroha_primitives` (5), `iroha_sumeragi` (2), `norito` (12) |
| `iroha_executor_data_model` | `norito` (1) |
| `iroha_genesis` | `iroha_data_model` (1), `iroha_sumeragi` (1), `norito` (3) |
| `iroha_model_base` | `norito` (2) |
| `iroha_plonk` | `iroha_pasta` (7), `norito` (2) |
| `iroha_sumeragi` | `blst` (1), `iroha_primitives` (1) |
| `iroha_torii_shared` | `norito` (1) |
| `iroha_version` | `norito` (2) |
| `ivm_artifact_admission` | `byteorder` (1), `ivm_abi` (2), `norito` (2) |
| `norito` | `sha2` (1), `simdutf8` (3) |
| `toml` | `norito` (1) |
| `tungstenite` | `base64` (1) |

The longest route is in `iroha_data_model`: `certified_outputs::verify_transfer_receipts → certified_outputs::TransferScope → fee_receipt::Schedule → quantity::Quantity`, which ends in `iroha_primitives`. A sample of the findings was read against the sources, and each was a real reference.

**Not measured.** Four packages do not pass the ordinary checks with this compiler at their frozen commits, so the rules could not be applied to them.

| Package | Reason |
| --- | --- |
| `iroha_config_base` | `E0330`: `os_file_snapshot` is not found in `src/source_graph.mkt`. The source appears to need compiler work that is not in this commit. |
| `iroha_config`, `iroha_p2p` | Their dependency `iroha_config_base` could not be checked. |
| `ivm` | `E0332`: `sha2::compress` is private to module `sha2`. |

**Not examined.** The measurement reads `.mkt` files. Stored proof scripts under `proofs/` are counted and not examined: 295 in `norito`, 67 in `sha2` and 10 in `simdutf8`.

## The missing edges

```diff
--- a/Kamotsu.toml        (iroha)
+++ b/Kamotsu.toml
@@ -24,3 +24,4 @@
 iroha_torii_shared = { path = "../iroha_torii_shared" }
 sha2 = { path = "../sha2" }
 tungstenite = { path = "../tungstenite" }
+iroha_primitives = { path = "../iroha_primitives" }
```

```diff
--- a/Kamotsu.toml        (iroha_core)
+++ b/Kamotsu.toml
@@ -20,3 +20,4 @@
 blake3 = { path = "../blake3" }
 iroha_model_base = { path = "../iroha_model_base" }
 norito = { path = "../norito" }
+byteorder = { path = "../byteorder" }
```

Both lines are valid for the compiler the libraries use today, because a path declaration needs nothing from milestone 7. They change each package's manifest and therefore its source identity and plan digest. They do not change the linked program, since both owners were already in the closure.

## Opting in

A package is held to the rules once its manifest says `strict_dependencies = true`. For the 72 measured packages that takes that line after `edition` in `[package]`, the two edges above, and `visibility = "public"` on the 38 edges of the table, for example in `norito`:

```toml
[dependencies]
sha2 = { path = "../sha2", visibility = "public" }
simdutf8 = { path = "../simdutf8", visibility = "public" }
```

With those changes applied to a copy of the frozen libraries, the same 14 runs report no finding in any of the 72 packages. A compiler older than milestone 7 refuses a manifest with either key as an unknown key, so the opt-in has to follow the toolchain release that carries it. The four packages that could not be measured stay as they are until they pass the ordinary checks.

Marking an edge public is a statement about the package's interface. Each of the 38 is a choice for the package's owner: the alternative is to take the dependency's item out of the public declaration. The table says where the item appears today, not which of the two is right.

## Limits

- An own definition that several public items reach is opened once, so the occurrence count of a finding, and a second module's finding for the same target, can be understated. A package and target pair is never missed.
- Stored proof scripts are not examined.
- The measurement shows which declarations are missing for the sources as they are. It cannot show that a declared dependency is unused.

## Frozen commits

| | | | |
| --- | --- | --- | --- |
| `adler2` `d1b14b6` | `aead` `7457ead` | `aes` `1c65a02` | `argon2` `7f5e2df` |
| `arrayvec` `4ee4c06` | `base64` `54fdc96` | `bech32` `41aa96f` | `blake2` `ec88ab5` |
| `blake3` `0e39612` | `blst` `3a267e7` | `byteorder` `5c62460` | `bytes` `3e02a64` |
| `chacha20` `5431c74` | `chacha20poly1305` `9f493ce` | `crc32fast` `c4ebd88` | `ctr` `e9f08f9` |
| `curve25519_dalek` `d25ceed` | `ed25519` `3c6134b` | `ed25519_dalek` `26f27cb` | `getrandom` `9ad28ea` |
| `ghash` `4dc5572` | `hex` `843b01f` | `hkdf` `bef91cf` | `hmac` `47e05d6` |
| `http` `9049e8e` | `httparse` `c051057` | `iroha` `5205a26` | `iroha_config` `7932a01` |
| `iroha_config_base` `685d481` | `iroha_core` `02a08d3` | `iroha_core_zk` `2b585e2` | `iroha_crypto` `cf22f54` |
| `iroha_data_model` `9df9eef` | `iroha_executor_data_model` `333c5ed` | `iroha_genesis` `314036f` | `iroha_model_base` `2d90d6f` |
| `iroha_observer_store` `8e0188e` | `iroha_p2p` `28192e8` | `iroha_pasta` `e47c60f` | `iroha_plonk` `af8671e` |
| `iroha_primitives` `47c9baa` | `iroha_sccp` `ce1f74b` | `iroha_sumeragi` `b250846` | `iroha_torii_shared` `f79af9b` |
| `iroha_version` `17daf43` | `itoa` `ff07100` | `ivm` `2833405` | `ivm_abi` `d565acf` |
| `ivm_artifact_admission` `effe08b` | `k256` `28824dd` | `kaigi_zk` `7a39d92` | `keccak` `04772bf` |
| `memchr` `8bd25ab` | `ml_dsa` `0126f6d` | `ml_kem` `bcbe9fc` | `module_lattice` `a61216c` |
| `norito` `cf2f34d` | `num_bigint` `2f05292` | `percent_encoding` `74215fa` | `poly1305` `c1d11ac` |
| `polyval` `f01e4c2` | `sha1` `798407b` | `sha2` `b6d8dbc` | `sha3` `69bbd96` |
| `simdutf8` `0984560` | `sm2` `95e9241` | `sm3` `20a3d1b` | `sm4` `e7db59f` |
| `soranet_pq` `a367073` | `subtle` `cf6f209` | `tempfile` `8af8e38` | `toml` `5729b2e` |
| `tungstenite` `b17a0ae` | `unicode_ident` `e3346b8` | `x25519_dalek` `3c747e6` | `zeroize` `a8cae4a` |
