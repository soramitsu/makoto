//! Stable codes of every diagnostic Kamotsu itself emits (letter `K`, `makoto_base::diag`).
//! Diagnostics of the components it drives keep their own codes (`E` front end, `U` Ukehi,
//! `W` Saniwa, `C` back end, `O` Ofuda and policy, `H` Harae).
//!
//! | Range | Area |
//! | --- | --- |
//! | `K00xx` | command line, package layout, I/O |
//! | `K01xx` | toolchain identity and infrastructure (never a verdict on the program) |
//! | `K02xx` | obligations and evidence |
//! | `K03xx` | release build |
//! | `K04xx` | `kamotsu verify` |
//! | `K05xx` | run, test, `test --native` |
//! | `K06xx` | fmt, explain, new, learn |
//! | `W0921` | [0.2] proof-time warning about instance counts (letter and number fixed by ch. 05 §11.7) |

// ---- K00xx: command line and I/O -------------------------------------------------------

/// The command line is not valid (unknown command or option, missing argument).
pub const USAGE: &str = "K0001";
/// A file or directory could not be read, written, created, renamed or removed.
pub const IO: &str = "K0002";
/// A source file of the package is not UTF-8 or not a valid source (see the attached code).
pub const SOURCE: &str = "K0003";
/// `kamotsu new`: the destination exists, or the name is not a package name.
pub const NEW: &str = "K0004";
/// `kamotsu why`: the requested package does not occur in the resolved graph.
pub const UNKNOWN_PACKAGE: &str = "K0005";
/// `--replace`: the replacement does not hold the named source library, is unused, or
/// cannot take every declaration of the package in this root. Nothing was compiled.
pub const REPLACEMENT: &str = "K0006";
/// `--expect-plan`: the plan of this operation is not the approved one, is incomplete, or
/// the supplied plan record is not the approved plan. Refused before any build step.
pub const PLAN_NOT_APPROVED: &str = "K0007";
/// R14: in a package with `strict_dependencies = true`, a source-written reference names an
/// item owned by a package its `[dependencies]` do not declare. The message names the item,
/// the owner, the manifest that should declare it and the route that links it today.
pub const UNDECLARED_REFERENCE: &str = "K0008";
/// R14: the public surface of a package with `strict_dependencies = true` exposes an item
/// owned by a package it does not declare with `visibility = "public"`. The message names the
/// declaration, the item, the route through aliases and own definitions, and the remedy.
pub const PRIVATE_EXPOSURE: &str = "K0009";
// -- update policy (milestone 8, package D) --
/// `update --apply`: the consuming root's `[updates] require_certified = true` admits only a
/// proposal whose every changed package is labeled `certified_compatible`, and this one has
/// a package that is not. Refused before anything is installed.
pub const UPDATE_NOT_CERTIFIED: &str = "K0012";
// -- end update policy --

// -- `compat` (milestone 8, package C) --
/// A compatibility input cannot be frozen or independently compiled.
pub const COMPAT_INPUT: &str = "K0010";
/// The two frozen inputs have different root package names.
pub const COMPAT_NAME: &str = "K0011";
/// A regenerated structural difference or a replayed public counterexample.
pub const COMPAT_BREAK: &str = "K0209";
/// Compatibility could not be established.
pub const COMPAT_UNKNOWN: &str = "K0210";
/// A supplied compatibility certificate failed binding, coverage or replay.
pub const COMPAT_CERTIFICATE: &str = "K0211";
// -- end `compat` --

// ---- K01xx: toolchain identity and infrastructure --------------------------------------

/// The pinned kernel toolchain (Lean 4.30.0 and the tool-owned Saniwa programs) is not
/// available on this host, so nothing about proofs can be decided here. Infrastructure, not
/// a verdict on the program.
pub const KERNEL_UNAVAILABLE: &str = "K0101";
/// The native release recipe or its required tools are unavailable on this host.
/// Infrastructure, not a verdict on the program.
pub const NATIVE_UNAVAILABLE: &str = "K0102";
/// The components of the running toolchain disagree about a pinned input (prelude, proof
/// library, termination support): the toolchain build is inconsistent and must be rebuilt.
pub const TOOLCHAIN_INCONSISTENT: &str = "K0103";
/// Two digests of the same object computed by two trusted components differ (e.g. the base
/// digest computed from Ukehi's goal list and the one Saniwa computed while building it).
/// Always a toolchain defect; the command stops.
pub const INTERNAL_MISMATCH: &str = "K0104";

// ---- K02xx: obligations and evidence ---------------------------------------------------

/// An open obligation: no evidence was accepted for it. The message gives its id, class,
/// span, claim and the reason (`no_evidence`, `rejected`, `inconclusive`).
pub const OPEN_OBLIGATION: &str = "K0201";
/// An obligation is `assumed`: its evidence was accepted, but it is conditional on the
/// assumption ledger.
pub const ASSUMED_OBLIGATION: &str = "K0202";
/// An assumption-ledger entry (`assume` statement or `axiom` item).
pub const LEDGER_ENTRY: &str = "K0203";
/// A stale proof script (its recorded goal digest differs from the regenerated one).
pub const STALE_SCRIPT: &str = "K0204";
/// The producer sandbox could not be started, so no evidence could be produced here
/// (infrastructure: the obligation is `inconclusive`).
pub const SANDBOX_UNAVAILABLE: &str = "K0205";
/// `kamotsu prove --item` names no item of the package.
pub const UNKNOWN_ITEM: &str = "K0206";
/// Native linear goal, certificate, or profile admission failed.
pub const NATIVE_PROOF: &str = "K0207";
/// The compiler could not establish a package's required proofs.
pub const COMPILATION_REFUSED: &str = "K0208";

// ---- K03xx: release build --------------------------------------------------------------

/// The release is refused: an obligation is not `proved`.
pub const RELEASE_NOT_PROVED: &str = "K0301";
/// The release is refused: the assumption ledger is not empty.
pub const RELEASE_LEDGER: &str = "K0302";
/// The release is refused by the bootstrap floor or the package policy (the attached
/// reasons carry the `O09xx` codes).
pub const RELEASE_POLICY: &str = "K0303";
/// The release is refused: two builds under the recipe gave different bytes.
pub const RELEASE_NOT_REPRODUCIBLE: &str = "K0304";
/// `--locked`: the lock is missing or out of date (details carry `O03xx` codes).
pub const LOCK_STALE: &str = "K0305";
/// The release could not be published (staging or the final rename failed); nothing new is
/// in `target/release/`.
pub const PUBLISH: &str = "K0306";

// ---- K04xx: verify ---------------------------------------------------------------------

/// `kamotsu verify` refused the certificate (summary; each reason has its own diagnostic).
pub const VERIFY_REFUSED: &str = "K0401";
/// Step 5: Saniwa did not accept the selected evidence for a goal.
pub const VERIFY_REPLAY: &str = "K0402";
/// Step 7: the rebuilt artifact differs from the presented artifact.
pub const VERIFY_ARTIFACT: &str = "K0403";
/// Step 7: the regenerated C or the recipe or tool identities differ from the recorded ones
/// (the attached mismatches carry `O07xx` codes).
pub const VERIFY_NATIVE: &str = "K0404";
/// The presented artifact cannot be read.
pub const VERIFY_ARTIFACT_IO: &str = "K0405";

// ---- K05xx: run and test ---------------------------------------------------------------

/// The program faulted (the message carries the fault identity and span).
pub const FAULT: &str = "K0501";
/// A contract check failed during execution (distinct from a fault).
pub const CONTRACT_VIOLATION: &str = "K0502";
/// A `#[test]` failed.
pub const TEST_FAILED: &str = "K0503";
/// An `example` failed in the interpreter.
pub const EXAMPLE_FAILED: &str = "K0504";
/// `test --native`: the native execution disagrees with the interpreter.
pub const NATIVE_DISAGREES: &str = "K0505";
/// `test --native`: a test or example could not be run natively (named reason).
pub const NATIVE_SKIPPED: &str = "K0506";
/// The interpreter hit a deterministic resource limit or could not run the program.
pub const INTERPRETER: &str = "K0507";

// -- `test --bounds` (milestone 8, package B) --
/// `test --bounds`: a direct registry range of the root has no usable declared inclusive
/// floor, or its floor is not a non-yanked release of the index.
pub const BOUNDS_FLOOR: &str = "K0508";
/// `test --bounds`: a case has no selection, or its lock cannot be recorded.
pub const BOUNDS_RESOLVE: &str = "K0509";
/// `test --bounds`: a resolved case failed during check or test.
pub const BOUNDS_CASE: &str = "K0510";
// -- end `test --bounds` --

// ---- K06xx: fmt, explain, new, learn ----------------------------------------------------------

/// `fmt --check`: a source file is not in canonical format.
pub const NOT_FORMATTED: &str = "K0601";
/// `explain`: no obligation with this id.
pub const UNKNOWN_OBLIGATION: &str = "K0602";
/// `learn`: ineligible function, invalid data or no acceptable candidate.
pub const LEARN: &str = "K0603";

// ---- [0.2] Proof economy (`kotowari/05-toolchain.md` §11.10) ---------------------------------

/// [0.2] Warning: one generic item has more than 32 instances in the program. It concerns proof
/// time only and never changes a verdict. Ch. 05 §11.7 assigns this Kamotsu warning the code
/// `W0921`, outside Kamotsu's `K` letter.
pub const MANY_INSTANCES: &str = "W0921";
