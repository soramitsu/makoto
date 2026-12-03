# Saniwa 0.1

## Reusing elaboration while editing proofs

`kamotsu prove` can reuse an audited Lean base under the package target directory.
The key covers the base builder, kernel, prelude, proof support, regenerated
definitions and ordered goal identities and statements. A hit requires a valid
local verifier receipt. Saniwa checks each compiled artifact's length and digest
while copying it into a fresh private import directory. It supplies the current
generated sources and ignores unrelated files. A failed check triggers full
elaboration. Proof scripts can change independently and their evidence still
requires kernel replay. Release builds and independent verification elaborate
the base afresh.

## Spec questions

- A1 prints numbered Lean definitions. Their text carries no obligation IDs. Saniwa takes the ordered IDs from the same trusted Ukehi run, pairs them with consecutive definitions starting at G1, and computes the digests from the emitted right-hand sides. The three-argument build interface reads an ordered canonical JSON array in `workdir/goal-ids.json`. The in-memory interface takes both inputs together. Revised A1 §1 specifies one empty line between the prologue and footer when there are zero declaration blocks.
- The work-package description refers to the wrapper in A1 §8.5. The revised wrapper is in §8.7. Its imports and theorem text are exact. The tool-owned exporter reads the resulting private theorem body in a second producer process.
- Revised A1 §9 settles the kernel build preimage. On the 0.1 arm64 macOS target Saniwa uses the tool-domain digest of the canonical path-sorted array of pairs consisting of the relative filename and lowercase raw SHA-256 of each installed file in `bin`, `include`, `lib`, and `share`. The toolchain handle separately exposes the release archive checksum recorded in `formal/lean/lean-toolchain.sha256`. `tests/base.rs` recomputes the inventory digest independently and compares it with the kernel identity used in the base digest.
- Revised A1 §1 fixes the trusted frontend recursion ceiling at `maxRecDepth := 4096`. A 256-arm byte match exercises this setting in the test suite. Trusted regeneration sets exactly three options, `autoImplicit := false`, `linter.unusedVariables := false` and `maxRecDepth := 4096`, and requires the entire diagnostic log to be empty. `Elab.async` and `Elab.inServer` keep their registered default `false`. Only `runFrontend` switches `Elab.async` on, and `Frontend.lean` does not call it. The producer wrapper also sets `Elab.async := false` (A2 §8) and a heartbeat ceiling.
- A2 §6 step 4: the screen refuses every reachable base declaration with `ConstantInfo.isUnsafe` or `ConstantInfo.isPartial`, and every constant that depends on one, before admission. `ScreenTest.lean` covers unsafe definitions, opaque declarations, inductive types, constructors and recursors, partial definitions, and their dependants. `tests/base.rs` covers the compiler's partial `_unsafe_rec` companion in a generated base.

## Bounded groups of obligations

`produce_many` groups up to 16 adjacent jobs with fixed tactic bodies. The
sandboxed frontend parses each exact wrapper, checks its own message log and
starts with a new command state over the original imported modules. It exports
directly from the checked kernel environment with the same term encoder used
for single wrappers. The exact list in `driver/batch.rs` includes the stock
Ukehi tactics and common fixed combinations of introductions, substitution,
arithmetic, simplification and `grind`. Other scripts
keep their own frontend, exporter, sandbox and scratch directory.

The host renews the producer watchdog once when the fixed frontend starts
each subsequent job, including after a failed tactic. On a watchdog stop the
host waits for worker exit, keeps completed jobs for independent replay, marks
the interrupted job inconclusive and starts the remaining jobs in a fresh
sandbox. Other worker failures split the group down to individual attempts.
Each successful export still requires a fresh replay. A failed tactic in one wrapper leaves that
obligation open and supplies its own diagnostic.

`check_many` binds and structurally checks every object before copying it to
a private verifier directory. One worker imports a verified snapshot once.
Each admission starts its own dedicated kernel thread under the same interrupt
ceiling. Replay starts each proof from the original environment, screens its
own references and independently audits its final theorem. The caller requires
one complete verdict per selected object in order. A failed group invocation
can retry individual objects. The wire format and certificate still contain
one evidence object per obligation.

## Producer sandbox (macOS Seatbelt)

`produce` runs the frontend and the exporter under `PROFILE` in `src/driver.rs`, which starts with `(deny default)`. The comments in the profile give the reason for each rule.

### The 0.1 production failure

The original engineer could not test this path. macOS refused `sandbox_apply` inside their already sandboxed shell. On a normal shell running macOS 27.2.1 (26B131), every producer process aborted before `main`. The kernel logged `Sandbox: saniwa-frontend(…) deny(1) file-read-data /`. This version of dyld opens the root directory itself while it locates the shared cache (`dyld4::CacheFinder`). When that read is denied, dyld stops the process with SIGABRT (`ignition_halt` → `abort_with_reason`). The old profile aborts `/usr/bin/true` the same way. The frontend died silently, and `produce` reported it as W0006 "producer did not finish with a clean diagnostic log".

The fix is one rule, `(allow file-read-data (literal "/"))`. It makes the root directory itself readable, including its entry names. It allows nothing below `/`. A successful run still logs three denials, which remain in force deliberately. None of them affects production.

- dyld probes `/System/Volumes/Preboot/Cryptexes/{OS,Rosetta}/System/Library/dyld`. It then uses the shared cache that the kernel has already mapped.
- The runtime opens `/dev/dtracehelper` for DTrace probe registration.
- libSystem sends `network-outbound` to `/private/var/run/syslog` for legacy ASL logging.

To diagnose, stream the log while a producer runs: `/usr/bin/log stream --style compact --predicate 'eventMessage CONTAINS "saniwa-"'`. On this host, `log show` did not keep the sandbox entries. In zsh, `log` is a shell builtin, so call `/usr/bin/log` explicitly.

### Failing closed

Before writing the wrapper, `produce` starts both producer programs under the profile with no arguments. Each must reply with exactly its usage line and exit with status 1. If not, `produce` returns W0005 and runs no script text. This covers a refused `sandbox_apply`, a missing launcher, a loader abort under the profile and a non-macOS host. A probe stopped by the 120-second watchdog returns W0012 instead (see *The host watchdog*), also before any script text is written. The A1 wrapper is never elaborated outside the sandbox. `tests/sandbox.rs` reruns itself inside an outer Seatbelt sandbox, where macOS refuses the nested profile. It checks for W0005, confirms that a marker-writing script did not run, and confirms that no file is left in the temporary directory. The producer tests skip their live-sandbox assertions only when an independent probe shows that this host cannot apply any deny-by-default profile. If the host can, any W0005 from `produce` is a test failure.

### What the profile enforces

`tests/sandbox.rs` checks each item with its own hostile proof script, submitted through `produce`. Each forbidden operation must fail with a permission error.

- **Network.** A TCP connection to a loopback listener owned by the test, a TCP listening socket, and a UDP datagram to a loopback socket owned by the test are all refused. The listener and the receiving socket independently see nothing. In a manual check, DNS resolution through `Std.Internal.IO.Async.DNS.getAddrInfo` also failed, with "unknown node or service".
- **Writes outside the scratch directory.** The test tries the home directory, the repository root, the verifier's receipt store under `formal/saniwa/.lake/base-receipts`, the pinned proof library, and the shared temporary directory. It also tries to overwrite, append to and delete a caller-owned file, and to create files in or overwrite the verifier's import snapshot. Every attempt is refused, and the test confirms afterwards that none of these paths exists and that the caller's file is unchanged. A manual check confirmed that hard links are refused, even inside the scratch directory. Writes through a symlink are checked against the resolved path. Saniwa opens producer outputs only after the producer has exited, and it rejects any output that is not a regular file.
- **Reads outside the allow-list.** The test creates one secret file in the home directory and one in the temporary directory, and also uses the caller's base directory, which is not the import snapshot. Reading each file is refused, and so is listing its directory or the home directory. The scratch directory and the import snapshot remain readable.
- **Process creation.** Spawning `/usr/bin/true`, `/bin/sh`, or the producer's own image (the only image `process-exec` allows) is refused, and so is `IO.Process.output`.

### What the profile does not enforce

- **File metadata.** Any path can be stat'ed, which reveals whether it exists and its size, times, owner and mode. dyld, libSystem and Lean's path resolution require this. A hostile script asserts this limitation.
- **Root directory entry names.** Anyone can list `/`, as a consequence of the dyld rule above. A hostile script asserts this limitation.
- **Reads within the allow-list.** The producer can read everything under the pinned Lean distribution, the proof library, the import snapshot, `/System/Library`, `/usr/lib` and `/private/var/db/dyld`, plus `/dev/null`, `/dev/random` and `/dev/urandom`.
- **System information.** `sysctl-read` permits every read-only kernel query, including the host name, OS version and hardware model. Without the rule, the producer aborts at startup. On this host, the producer queries `hw.ncpu`, `hw.pagesize_compat`, `hw.ephemeral_storage`, `kern.bootargs`, `kern.iossupportversion`, `kern.osproductversion`, `kern.osvariant_status` and `security.mac.lockdown_mode_state`. The rule could be narrowed to those names with `sysctl-name` filters, at the cost of tying the profile to one OS release.
- **Exfiltration through outputs.** Anything the producer can read may leave the sandbox in its outputs. It can travel in the evidence, for example as a literal inside a proof term that still replays. Evidence is stored and bundled with releases. It can also travel in the unsolved-goal residue notes of a W0006 diagnostic.
- **Resources.** The profile sets no disk quota on the scratch directory, and no OS limit on memory, CPU or threads. The host watchdog bounds each producer step as described below. The heartbeat and memory settings of the Lean frontend are cooperative, and a script can raise them.

### The host watchdog

Each producer step has 120 seconds of wall time by default. Set `SANIWA_PRODUCER_SECONDS` to a whole number from 1 through 1800 for a different budget. Missing, malformed and out-of-range values use 120 seconds. A fixed batch renews the deadline once as each new goal starts. The budget is local to the host and leaves proof identity, deterministic limits and independent replay unchanged.

When time runs out, the host stops the process and returns `W0012`. Kamotsu leaves the obligation open as `inconclusive` and exits 3 when that is the only reason. The lock records no proof failure for that attempt. The preliminary sandbox startup probe always has a fixed 120-second deadline. A probe timeout also yields `W0012` before any script text exists. Other probe failures yield `W0005`.

The test hook `SANIWA_TEST_WATCHDOG_MS` can only shorten the configured producer deadline. The sandbox tests run a looping script with both settings and check that the shorter deadline wins. Kamotsu's `tests/lock.rs` checks how an inconclusive result affects the lock.

## Diagnostics from Lean

- **`W0003` for a generated module.** The tool-owned frontend reports every message of a trusted module (`MakotoPkg.Defs`, `MakotoPkg.Goals`) on standard error as one JSON object per line (`kind = "message"`, severity, line, column, text; `requireClean` in `Frontend.lean`). `Base::build` turns them into the diagnostic's notes, `MakotoPkg/<Module>.lean:<line>:<column>: <severity>: <text>`. The source path is the relative one the frontend was given, so no host path appears. The text is in terms of generated names; mapping them to source items is the caller's job (Kamotsu has Ukehi's name map). For the producer wrapper the frontend still reports only unsolved-goal residues.
- **`W0002`.** When provisioning compiles the pinned library, `lean`'s messages for the module (`Makoto/Proof/<M>.lean:<line>:<column>: …`, with their continuation lines) become notes. When the Lake build of the tool-owned programs fails, its `error:`/`warning:` lines become notes, or its last lines if it printed none.
- **Bounds.** Both pipes are already cut at 64 KiB while draining. At most 12 messages are kept, each cut at 4096 bytes (on a character boundary, with a marker), and a final note counts the omitted ones. The notes are diagnostic text only. They never enter a digest or a verdict.

## `produce` returns the replay's verdict

`produce` replays the evidence it exports (`check` of `evidence.encode()`, against the requested goal and base) before it returns. It now returns `Produced { evidence, axioms }` with that replay's audited axiom set, so that a caller that keeps exactly those bytes need not replay them again just to learn the set. This changes nothing for a release or a verifier: Kamotsu's `build --release` replays everything it bundles, and `kamotsu verify` replays every bundled object.
- **Self exec.** `execve` of the producer's own image, without fork, is allowed. The image stays in the same sandbox.
- **Untested denials.** No rule allows signals to other processes, Mach service lookups, IOKit or POSIX shared memory, so `(deny default)` should refuse them. No hostile script exercises them.

## Requests

- Add a streaming digest API to `makoto-base` with `DigestWriter::new(kind: DigestKind) -> DigestWriter`, `impl std::io::Write for DigestWriter`, and `DigestWriter::finish(self) -> Digest`. Saniwa currently streams verifier manifests and compiled artifacts through a local adapter and checks its results against `makoto_base::digest` in tests.
