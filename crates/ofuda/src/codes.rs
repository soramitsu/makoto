//! Stable codes of every diagnostic and policy reason emitted by this crate.
//!
//! The letter `O` is the Ofuda/policy area (`makoto_base::diag`). Codes are stable across
//! releases: a code is never reused for a different condition.
//!
//! | Range | Area |
//! | --- | --- |
//! | `O00xx` | TOML documents: `Kamotsu.toml`, `Kotowari.toml`, `Kamotsu.lock` |
//! | `O01xx` | manifest semantics |
//! | `O02xx` | policy file semantics |
//! | `O03xx` | lock file and `--locked` comparison |
//! | `O04xx` | source inventory |
//! | `O05xx` | interface digests |
//! | `O06xx` | strict Ofuda decoding (and validation before writing) |
//! | `O07xx` | Ofuda comparison (regenerated against presented) |
//! | `O08xx` | evidence bundle |
//! | `O09xx` | policy refusal reasons (bootstrap floor, package and verifier policy) |
//!
//! [0.2] `O0920`–`O0939` are the manifest, policy and Ofuda fields of the 0.2 services profile
//! (`kotowari/05-toolchain.md` §11.7). A 0.1 toolchain issues none of them.

// ---- O00xx: TOML documents ----------------------------------------------------------------

/// The text is not valid TOML (syntax error, duplicate key, integer out of range).
pub const TOML_SYNTAX: &str = "O0001";
/// A table that the document's schema does not define.
pub const UNKNOWN_TABLE: &str = "O0002";
/// A key that the table's schema does not define.
pub const UNKNOWN_KEY: &str = "O0003";
/// A value of the wrong TOML type (e.g. a string where a Boolean is required; any float or
/// date-time).
pub const WRONG_TYPE: &str = "O0004";
/// A value of the right type that the schema does not accept.
pub const INVALID_VALUE: &str = "O0005";
/// A required table or key is absent.
pub const MISSING: &str = "O0006";
/// A feature outside the 0.1 profile (dependencies, a future capability, a library package).
/// The message names the feature.
pub const UNSUPPORTED: &str = "O0007";

// ---- O01xx: manifest ----------------------------------------------------------------------

/// `[toolchain] makoto` names a toolchain other than the running one.
pub const TOOLCHAIN_MISMATCH: &str = "O0101";

// ---- O02xx: policy file -------------------------------------------------------------------

/// `reviewers` appears in a package policy; it belongs to the verifier policy only.
pub const REVIEWERS_IN_PACKAGE_POLICY: &str = "O0201";
// -- `[updates]` (milestone 8, package D) --
/// `[updates]` appears in a verifier policy; it belongs to a consuming root's own
/// `Kotowari.toml`, where it governs `kamotsu update` and nothing else.
pub const UPDATES_IN_VERIFIER_POLICY: &str = "O0202";
// -- end `[updates]` --

// ---- O03xx: lock --------------------------------------------------------------------------

/// The lock parses but its bytes are not the canonical rendering of its content.
pub const LOCK_NOT_CANONICAL: &str = "O0301";
/// Two lock entries for one obligation id.
pub const LOCK_DUPLICATE: &str = "O0303";
/// `--locked`: the toolchain identity recorded in the lock differs.
pub const LOCKED_TOOLCHAIN: &str = "O0310";
/// `--locked`: a regenerated obligation has no lock entry.
pub const LOCKED_MISSING: &str = "O0311";
/// `--locked`: a lock entry names an obligation that was not regenerated.
pub const LOCKED_EXTRA: &str = "O0312";
/// `--locked`: the goal digest differs.
pub const LOCKED_GOAL: &str = "O0313";
/// `--locked`: the proof (script digest or portfolio) differs.
pub const LOCKED_PROOF: &str = "O0314";
/// The resolved dependency closure differs from the locked source trees.
pub const LOCKED_DEPENDENCY: &str = "O0316";
/// `prove --item`: a replacement entry does not belong to the selected item.
pub const LOCK_FOREIGN_ENTRY: &str = "O0315";

// ---- O04xx: source inventory --------------------------------------------------------------

/// An I/O error while reading the package.
pub const INVENTORY_IO: &str = "O0401";
/// A required file or directory is missing (`Kamotsu.toml`, `src/`, `src/main.mkt`, the file
/// of a declared module).
pub const MISSING_SOURCE: &str = "O0402";
/// A symbolic link where a source file or source directory is expected.
pub const SYMLINK: &str = "O0403";
/// A source path that is not a regular file (or a source directory that is not a directory).
pub const NOT_REGULAR: &str = "O0404";
/// A `.mkt`, `.spec.mkt` or `.proof.mkt` file that belongs to no declared module.
pub const UNDECLARED_COMPANION: &str = "O0405";
/// A proof script under `proofs/<module>/` for a module that is not declared.
pub const SCRIPT_UNDECLARED_MODULE: &str = "O0406";
/// A proof script for an item that the module does not define.
pub const SCRIPT_UNDECLARED_ITEM: &str = "O0407";
/// A `.proof` file outside `proofs/<module>/`.
pub const MISPLACED_SCRIPT: &str = "O0408";
/// Two paths that collide under case folding, or a path that differs from the expected one
/// only by case.
pub const CASE_COLLISION: &str = "O0409";
/// A file name that cannot name a source (not UTF-8, not ASCII, not an identifier-based name).
pub const INVALID_NAME: &str = "O0410";
/// A path that is not a normalized package-relative path (absolute, `..`, `.`, empty
/// component, backslash, colon, control character) and so could escape the package.
pub const PATH_ESCAPE: &str = "O0411";
/// An invalid module declaration (not an identifier, `main`, duplicate, case collision).
pub const INVALID_MODULE: &str = "O0412";

// ---- O05xx: interface digests -------------------------------------------------------------

/// A spec file uses a module that has no spec file, or is unknown.
pub const INTERFACE_UNKNOWN_USE: &str = "O0501";
/// The spec-use graph of the modules is cyclic.
pub const INTERFACE_CYCLE: &str = "O0502";
/// The same module is given twice.
pub const INTERFACE_DUPLICATE: &str = "O0503";
/// A module name or edition that is not valid.
pub const INTERFACE_INVALID: &str = "O0504";

// ---- O06xx: Ofuda decoding ----------------------------------------------------------------

/// The bytes are not UTF-8.
pub const OFUDA_NOT_UTF8: &str = "O0601";
/// The text is not Makoto canonical JSON (syntax, whitespace, key order, escapes, floats).
pub const OFUDA_NOT_CANONICAL: &str = "O0602";
/// A field that the schema does not define.
pub const OFUDA_UNKNOWN_FIELD: &str = "O0603";
/// A field that the schema requires is absent.
pub const OFUDA_MISSING_FIELD: &str = "O0604";
/// A value of the wrong JSON type.
pub const OFUDA_WRONG_TYPE: &str = "O0605";
/// A value outside the schema's vocabulary or syntax.
pub const OFUDA_INVALID_VALUE: &str = "O0606";
/// A digest that is not `sha256:` followed by 64 lower-case hex digits.
pub const OFUDA_BAD_DIGEST: &str = "O0607";
/// An Ofuda format version this implementation does not read.
pub const OFUDA_VERSION: &str = "O0608";
/// A list that is not in its canonical order, or has duplicate entries.
pub const OFUDA_ORDER: &str = "O0609";
/// A record that contradicts itself (class and id, status and evidence, an exemption with
/// negative examples, an example goal of another class).
pub const OFUDA_INCONSISTENT: &str = "O0610";

// ---- O07xx: comparison --------------------------------------------------------------------

/// A normative field differs between the regenerated and the presented Ofuda.
pub const FIELD_DIFFERS: &str = "O0701";
/// An entry of a keyed list (obligation, source file, interface, example record, ledger
/// entry) was regenerated but is absent from the presented Ofuda.
pub const ENTRY_MISSING: &str = "O0702";
/// An entry of a keyed list is in the presented Ofuda but was not regenerated.
pub const ENTRY_EXTRA: &str = "O0703";
/// The same entries in a different order.
pub const ORDER_DIFFERS: &str = "O0704";

// ---- O08xx: evidence bundle ---------------------------------------------------------------

/// An I/O error while reading or writing the bundle.
pub const BUNDLE_IO: &str = "O0801";
/// The bundle path is missing, a symbolic link or not a directory (or, when writing,
/// already exists).
pub const BUNDLE_NOT_DIR: &str = "O0802";
/// An entry of the bundle directory that is not a regular file named by 64 lower-case hex
/// digits.
pub const BUNDLE_UNEXPECTED: &str = "O0803";
/// A file whose evidence digest is not its name.
pub const BUNDLE_DIGEST: &str = "O0804";
/// An evidence digest referenced by the Ofuda has no file in the bundle.
pub const BUNDLE_MISSING: &str = "O0805";
/// A file in the bundle that the Ofuda does not reference.
pub const BUNDLE_UNREFERENCED: &str = "O0806";

// ---- O09xx: policy refusal reasons --------------------------------------------------------

/// Bootstrap floor: an obligation is not `proved`.
pub const NOT_PROVED: &str = "O0901";
/// Bootstrap floor (and `allow_unproven_assumptions = false`): the assumption ledger is not
/// empty.
pub const LEDGER_NOT_EMPTY: &str = "O0902";
/// Bootstrap floor: evidence depends on an axiom outside `propext`, `Quot.sound`,
/// `Classical.choice` (e.g. a native-evaluation axiom).
pub const AXIOM_NOT_ADMITTED: &str = "O0903";
/// Bootstrap floor and `rebuild = true`: the artifact was not reproduced.
pub const NOT_REPRODUCED: &str = "O0904";
/// Bootstrap floor and `rebuild = true`: the rebuild has not been performed (native checks
/// pending — at most a "source-proof replay passed" outcome).
pub const REBUILD_PENDING: &str = "O0905";
/// Bootstrap floor: the capability sets are not nested (`reachable ⊆ used ⊆ granted`).
pub const CAPABILITY_CONFINEMENT: &str = "O0906";
/// Bootstrap floor: the summary does not count the obligation list.
pub const SUMMARY_INCONSISTENT: &str = "O0907";
/// `minimum_stage` is above the certificate's stage.
pub const STAGE_TOO_LOW: &str = "O0910";
/// The kernel build is not in the policy's accepted `kernels`.
pub const KERNEL_NOT_ACCEPTED: &str = "O0911";
/// A public exec function whose contract is not declared in a `.spec.mkt` file.
pub const CONTRACT_NOT_SEALED: &str = "O0912";
/// Fewer positive examples than the policy's minimum for a public exec function.
pub const POSITIVE_EXAMPLES: &str = "O0913";
/// Fewer negative examples than the policy's minimum for a non-exempt public exec function.
pub const NEGATIVE_EXAMPLES: &str = "O0914";
/// `review_attestations > 0`: attestation signatures are not verified in 0.1, so this fails
/// closed.
pub const ATTESTATIONS_UNAVAILABLE: &str = "O0915";
/// A capability outside the policy's `allow` ceiling.
pub const CAPABILITY_NOT_ALLOWED: &str = "O0916";
/// An obligation of a family required by `[verification]` is not `proved`.
pub const FAMILY_NOT_PROVED: &str = "O0917";
/// `verified_codegen = true`: demands stage S3 and verified code generation, which no
/// bootstrap build has.
pub const VERIFIED_CODEGEN: &str = "O0918";
/// `allow_unproven_assumptions = true`: refused for release builds in 0.1.
pub const UNPROVEN_ASSUMPTIONS: &str = "O0919";

// ---- [0.2] O0920–O0939: manifest, policy and Ofuda fields of 0.2 ------------------------------

/// [0.2] A 0.1 profile was requested from a 0.2 toolchain in a way it cannot honour.
pub const PROFILE_01_REQUESTED: &str = "O0920";
/// [0.2] `[runtime]` is invalid (a value outside its range, an unknown key), appears in a
/// library, appears in a package with neither `thread` nor a host effect, or sets `workers`
/// or `task_stack_kib` without `thread` (ch. 05 §11.1; front-end side `E0434`).
pub const RUNTIME_TABLE: &str = "O0921";
/// [0.2] `[policy] allow_partial = false` and a partial function is reachable (ch. 05 §11.2).
pub const PARTIAL_NOT_ALLOWED: &str = "O0922";
/// [0.2] A capability name in a manifest or policy that is none of the eight effect names
/// `io alloc fs net time rand env thread`.
pub const UNKNOWN_CAPABILITY: &str = "O0923";
