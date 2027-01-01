# kamotsu — notes

Work package K: Kamotsu (the build tool and the pipeline library), `makotoc`, Harae and the
end-to-end pipeline. `examples/transfer` goes through `check`, `test`, `test --native`,
`build`, `build --release` and `verify` (built-in strict policy), offline.

## Public API (library `kamotsu`)

```rust
pub fn package::load(root: &Path) -> Result<Package, LoadError>;      // one snapshot → front end → inventory → interfaces
pub fn compiler::check<'a>(ctx: &Ctx, pkg: &'a Package) -> Result<VerifiedPackage<'a>, i32>;
pub fn prove::generate(pkg: &Package) -> Result<Generated, Diagnostics>; // Ukehi: obligations, Defs/Goals, proof store
impl Generated { pub fn base_digest(&self, kernel: &Digest) -> Digest; pub fn goal_ids(&self) -> Vec<String>; }
pub fn prove::plan(pkg, g) -> Vec<Plan>;                                // stored script or the hint's default (portfolio)
pub fn prove::build_base(workdir, g, kernel) -> Result<BaseDir, Diagnostics>; // Saniwa base, digest cross-checked; W0003 explained
pub fn prove::explain_rejected_module(g, d) -> Diagnostic;              // W0003: Lean's messages → source items
pub fn prove::attempt(base, plan, cache, replay_produced) -> Outcome;   // produce (or cache) + replay verdict
pub fn prove::attempt_all(base, plans, selected, options, progress) -> Vec<Option<Outcome>>;
pub fn prove::replay(base, id, bytes) -> Outcome;                       // replay only (verify)
pub fn prove::inconclusive(outcome) -> bool;                            // open for reason `inconclusive`
pub fn commands::prove::lock_entries(proved, only, previous) -> Vec<LockEntry>;
pub fn certify::source_ofuda(pkg, g, toolchain, base) -> Result<Ofuda, Diagnostics>;
pub fn certify::{apply_replay, apply_rebuild, apply_policy, package_verdict, facts, examples, singleton_outcome};
pub fn native::recipe() -> Result<Recipe, Diagnostics>;
pub fn native::emit(verified: &VerifiedPackage<'_>, mode: Mode, target: Option<Target>) -> Result<String, Diagnostics>;
pub fn identity::{locate, build_digest, proof_library_digest, support};
pub fn release::release(ctx, &ReleaseOptions) -> Result<Released, i32>;  pub fn release::publish(target, staged, ofuda_digest);
pub fn verify::verify(ctx, ofuda, artifact, policy, &VerifyOptions) -> Outcome3; // Accepted{ofuda,artifact,policy} | SourceProofReplayPassed | Refused{step} | Inconclusive
pub mod commands;   // check, prove, build, run, test, fmt, lint, explain, audit, new — each `run(&Ctx, …) -> i32`
```

Ordinary compiler commands start with the embedded prover and require proof replay before
emission or execution. Releases and independent verification use the same compiler admission
rule and add policy checks, artifact reproduction and certificate handling.

## Decisions

### Toolchain identity and build digest

- `makoto` = the workspace version (`0.1.0`); `stage` = `S0` (`ofuda::TOOLCHAIN_STAGE`).
- `build` = `digest(tool, inventory)`, where the inventory (computed by `build.rs` at compile
  time) is the canonical JSON array, sorted by path, of `[workspace-relative path, lower-case
  SHA-256]` for: the root `Cargo.toml` and `Cargo.lock`; every crate's `Cargo.toml`,
  `build.rs` and every file under its `src/`; the C sources and headers under
  `crates/makoto-cgen/vendor/mimalloc/`; the embedded `std/*.mkt` files, including
  `std/intrinsics.spec.mkt`; `formal/lean/{lean-toolchain,lean-toolchain.sha256,Makoto.lean,
  lakefile.toml,lake-manifest.json}` and `formal/lean/Makoto/**/*.lean`; `formal/saniwa/*.lean`, its
  `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` and `Saniwa/**/*.lean`; then `["rustc", <rustc -vV>]`.
  The build and the separate 0.2 `std` and `intrinsic_contracts` digests use the same
  snapshot. Compilation fails if the front end embeds different contract bytes.
  Rust builds are not byte-reproducible across profiles and hosts, so the bootstrap names
  its build by what it was built from. Tests, docs and generated output are excluded. Any
  change to any toolchain source is a different toolchain (and makes every lock stale).
- `kernel` = `lean4` `4.30.0`, build = Saniwa's installed-file inventory digest.
- `prelude` = Ukehi's prelude digest; checked equal to Saniwa's at run time (`K0103`).
- `proof_library` = `digest(proof-library, canonical JSON [[path, digest(source, bytes)]])`
  over `formal/lean/Makoto/Proof/*.lean` (sorted), embedded at compile time and checked at
  run time to be byte-identical to the sources of the library Saniwa's producer imports
  (`K0103` otherwise — e.g. when the library was edited between two crate compilations).
- `portfolio` = `ukehi_auto/1`; `ukehi_rules` = `ukehi::RULE_VERSION`; `saniwa_profile` =
  `saniwa::evidence::PROFILE`.
- The base `support` member is `[["Makoto.Proof.Termination", digest(source, bytes)]]`.

### Where the Lean libraries are at run time

Saniwa locates them (Kamotsu does not choose): the pinned Lean distribution under
`$ELAN_HOME/toolchains/leanprover--lean4---v4.30.0` (`ELAN_HOME` defaults to `~/.elan`), and
the tool-owned Lean sources in `share/makoto/formal/saniwa` under the installed toolchain.
Source builds use `formal/saniwa` in the checkout. Saniwa builds the replay programs and
keeps its verifier receipts under that directory's `.lake`. The binaries embed the Makoto
proof library sources.

### Layout under `<package>/target/`

```text
debug/<name>                    checked build (kamotsu build)
release -> releases/<ofuda hex> the published release: a symbolic link, replaced atomically
releases/<ofuda hex>/<name>, <name>.ofuda, <name>.evidence/
kamotsu/base/                   Saniwa replay bases (removed after each command)
kamotsu/evidence/               default Lean evidence cache
kamotsu/build-history-v1.json   latest attempt and successful per-operation baselines
kamotsu/staging/                release staging (removed after each command)
kamotsu/checked/, kamotsu/native/   scratch of build and test --native
kamotsu/verify/run-<pid>-<id>/  scratch for one native verifier rebuild
```

The default native witness store is `$XDG_CACHE_HOME/kamotsu/witnesses/v2`, falling
back to `$HOME/.cache/kamotsu/witnesses/v2`. `KAMOTSU_EVIDENCE_CACHE=<dir>` sets the
cache root for either proof profile. `off` disables reuse. The native store keys each
witness by toolchain build, proof profile, producer version, rules, prelude, canonical
statement and its transitive definitions. Each reader holds a per-key lock through
replay and checks the type and size of the opened file. On Unix, readers and
writers access entries relative to the locked directory descriptor without
following symbolic links. New evidence files have owner-only permissions.
The producer rebinds a candidate to the current base, obligation ID and full
goal digest before the normal checker decides whether to accept it. Independent
verification reads only the supplied evidence and checks its bindings unchanged.
Writers publish accepted evidence atomically. After writes, Kamotsu reclaims the
oldest published witnesses above the byte budget, skipping active keys. A pass reads
every entry of the store, so passes start at least an hour apart, and a run never
waits for one in another process. The store can exceed the budget between passes. The
default budget is 256 MiB and `KAMOTSU_WITNESS_CACHE_BYTES` overrides it.

Each release stages a fresh generation under `kamotsu/staging/` and authenticates
any source sidecar. Under the writer lock, Kamotsu compares any existing
`releases/<Ofuda hex>` with the staged inventory, file types, execute bits and
bytes. A match reuses the generation. A difference refuses publication and names
the first differing path. The operator can inspect and remove the divergent
directory, then release again. A successful switch of `target/release` retains its
immediate predecessor and removes older generations. Republishing the current
generation preserves both. The success report includes both paths.

The source lock the release loaded decides the Ofuda version: none gives version 1,
a fully pinned lock version 2 with the `<name>.sources/` sidecar, and the format 3
lock of an editable root version 3 without a sidecar (`certify::source_ofuda`). In
the model the version is `ofuda::ofuda::SourceMode`, which carries the bound lock
digest. `verify` checks a version 3 certificate in the root's directory: before
compiling, it requires a format 3 `Kamotsu.sources.lock` with the bound digest
(`verify::select_sources`).

Registry resolution requires a reviewed binding for each path dependency. The
root's own manifest may declare a registry range, the root itself has its version
request, a held lock entry can replay even after a yank, and a repeatable
`--pin NAME=VERSION` supplies an exact operator requirement. Each pin must match
the final selection. Updating an unranged path target releases its held entry and
requires a pin. An unbound path refuses the solve at the declaring version.
Unavailable candidates require acquisition and authentication failures identify
the failing record. Authenticated candidates can be bypassed for an incompatible
toolchain, a module ownership conflict or a binary in a library position.

For registry fetch or update over a lock, `--previous-index OLD` must match the
lock's index digest. Kamotsu checks every record in OLD against the supplied index
before acquisition. With the lock alone, it reports the checked record count and
states that it did not check the history of unselected versions.

The `plan` package records and `why` record give each selected package's
directory. Their `pin` is null for editable packages and replacements. A pinned
package carries its Git origin, revision and tracked-file SHA-256. The
`source_lock` on a format 3 plan identifies the consuming root's canonical lock.

### Messages and exit status

For a 0.2 package, a successful `build --release` or fully accepted
`verify` reports the scope of the specification check at stage S0 in
`Kotowari` status messages. Both paths use locally regenerated fields.
They list any linked runtime component IDs and mark each entry point
present in the `partial` list as “partially correct: termination not
proved”. A permissive policy alone does not trigger the warning. A
refusal or source-only replay never emits this acceptance summary.
See [the CLI regressions](../../toolchain/package-tests/service-wording.sh).

Human output prints one line per step, `{component:>12}  {message}`, on standard
error. Results from `explain` and `audit` go to standard output.

`makoto_base` limits each human diagnostic excerpt to 240 Unicode scalars around
the start of the span. Ellipses mark omitted text. Control characters, including
tabs in the source line, and bidirectional formatting marks appear as escapes.
The location still gives the one-based scalar column in the original line.
An offset inside a multibyte scalar points to its start. Machine-readable
diagnostics retain the original text fields and full span coordinates.

`--message-format json`: one Makoto canonical JSON object per line on standard output
(`kamotsu run`: on standard error, since standard output is the program's). Every object has
`"schema": "makoto.kamotsu.message.v0"` and a `"kind"`:

| kind | fields |
| --- | --- |
| `status` | `component`, `message` |
| `workspace-member` | `member`, `root`, `phase` and the member's `exit_code` on completion |
| `build-history` | `root`, `operation`, `exit_code`, `plan_digest` (null if discovery failed), `replaced` (`NAME=DIR` per local replacement), and `recorded` |
| `witness-cache` | `package`, `profile`, `searches`, `replays`, `cache_hits`, `rejected`, `bytes_read`, `bytes_written` |
| `performance` | [Build performance](../../docs/performance.md) with `--explain-performance` gives `package`, `mode`, `functions`, `compiler_status` and `compiler` (null for source-only reports) |
| `proof-coverage` | Native replay totals, ordered `obligations`, `translation_counts`, definition diagnostics and `generic_items` grouped by qualified template name |
| `rebuild` | latest attempt's `root`, `operation`, `exit_code`, `plan_digest`, `replaced`, requested `step`, `step_status`, `changes`, `first_affected_step`, and native proof work |
| `diagnostic` | `severity`, `code`, `message`, `location` (`file`, `line`, `column`, `end_line`, `end_column` or `null`), `labels`, `notes` (`Diagnostic::to_json`) |
| `text` | `text` |
| `plan` | `root`, `operation`, `plan_digest`, `approvals` (per command class: `commands`, `for`, `native_required`, `kernel_required`, `approval_digest`, `status` `measured`/`not-measured`/`unavailable`, `unmeasured`), `source_lock`, `locked`, `packages` (with `replaced`), `edges` (with `selected_source`, `replaced`), `replacements`, `toolchain`, `proof_profile`, `recipe`, `native_tools`, `steps`, `settings` (outside the plan) |
| `plan-approval` | `--expect-plan`: `root`, `command`, `expected`, `actual` (`plan`: `approves`), `source_plan_digest`, `matched`, `complete`, `unmeasured`, `plan_file`, `compared_with` (`plan-file`/`build-history`/null), `changes` (`input`, `old`, `new`, `first_affected_step`) |
| `why` | `root`, `package`, `version`, `directory`, `source_digest`, `pin`, `replaced`, `replacements`, `path_count`, `paths`, `edges`, `truncated`, `streamed` |
| `why-path` | `root`, `package`, `path`. When `streamed` is true, each complete path follows the summary as one record. |
| `check` | `package`, `core`, `sources`, `functions`, `spec_functions`, `lemmas`, `examples` |
| `undeclared-reference`, `private-exposure` | `check --strict-dependencies`, one record per rule, referring package and module, and target package, in that order: `package`, `module`, `target`, `item`, `route`, `location` (`file`, `line`, `column` of the first occurrence by logical path and span), `occurrences`, `manifest`; `private-exposure` also `declaration`. A reference's `route` is the declared route that links `target` today; an exposure's is the declaration, the definitions and aliases opened, and the item |
| `strict-dependencies` | closes `check --strict-dependencies`: `packages_enumerated`, `packages_measured`, `packages_blocked` (`package`, `reason`), `findings` (count per rule), `unexamined_proof_scripts` (per package, stored scripts under `proofs/` that were not examined) |
| `obligation` | `id`, `class`, `span`, `status`, `reason`, `proof` (prove; makotoc: `number`, `goal`, `claim`, `depends_on`) |
| `test`, `example` | `name`, `mode` (`interpreter`/`native`), `passed`; `native` records also `skipped` |
| `release` | `package`, `ofuda`, `artifact`, `obligations`, `dir`, immutable `generation` path and public `link`. A version 2 or 3 certificate also gives the bound `source_lock` digest; a version 1 record has no such field. |
| `release-divergent` | `package`, `ofuda`, `generation` and first differing relative `path`. A non-UTF-8 path also carries its raw bytes in `path_hex`. |
| `registry-diff` | `registry`, old and new snapshot digests, `extends`, record `changes` |
| `registry-coverage` | `locked_records` counts the checked pins. `full_history` records whether the check included unselected history. Indexed fetch and update over a lock also include this object as `registry_coverage`; the update digest binds that scope. |
| `fetch` | Registry fetches include the selected `registry` and a sorted, de-duplicated `bypassed` list of candidate names, versions and reasons. For an editable root, `packages` and `registry.versions` contain the registry pins only, and `registry` omits `root_requirement`. |
| `update` | Schema `makoto.source-update.v2`. `packages` sorts the named targets, so their order has no effect on the digest. `targets` gives each one's `outcome` (`moved` or `kept`, with `reason`), `old` and `new` version and pin, and in `not_taken` the newer releases it did not take, each with its `kind` (`excluded`, `bypassed` or `yanked`), `reason` and blocking `held` releases. `introduced` and `dropped` name packages that enter or leave the lock. `unchanged` is true only when the proposed lock has the starting lock's bytes. Registry proposals also include `bypassed` (authenticated candidates refused under R8), `excluded` (releases a range excluded, with any blocking `held` release), old and proposed registry findings, any `operator_pins` and `versions`. A lower proposed version carries `downgrade: true`. For a format 3 lock `packages` may be empty, and the record adds `forced` (each declaration-forced release with the fields of a target and `causes`: declaring `package`, `manifest` path relative to the root, `line`, `column`, and the `old` and `new` request), `declarations` (`requests`: each added, removed or changed source request of an editable package with `package`, `manifest`, `dependency`, `line` and `column` where it is still declared, `old` and `new`; `added`: editable packages that joined the closure with their `manifest`; `removed`: names that left it), `transitions` (`package`, `old` and `new`, each `editable` or `registry`) and `editable` (each editable package of the proposed side with `manifest`, `capabilities` and `policy` digest). `source_snapshots`, `policies` and `capabilities` then compare registry pins only. The proposal digest covers these fields; a v1 digest no longer applies. |
| `verify` | `outcome` (`accepted`, `source-proof replay passed`, `refused`), digests or `reasons` |
| `explain` | `id`, `goal`, `status`, `provenance`; for the code `K0008` or `K0009`, `id` and `explanation` |
| `audit` | `granted`, `used`, `reachable`, `functions`, `ledger`. With `--index`, `registry` gives the name, index digest and findings, including when package checking fails. |
| `run` | `exit_status`, `unknown_checks` |

Each row of `generic_items` reports `item`, `instance_count`, `searches`, `replays`,
`replayed`, `open` and `elapsed_us`. Coverage searches afresh for each obligation.
`replays` counts checker invocations, and `replayed` counts goals that closed.
The time sums the workers' search and replay durations in microseconds. It can
exceed wall time when workers run concurrently. More than 32 instances of one
generic function trigger warning `W0921`. Repeated calls to the same instance
count once.

An `interpreter` example record also has `contract` (`admits` or `forbids`) and
`stated_outcome_matches`. The latter is a Boolean for an executed positive example
and `null` for negative or unexecuted examples. On a normal return that differs from
the admitted outcome, `difference` gives the first differing component as display
strings `path`, `stated` and `observed`. Otherwise `difference` is `null`. The
contract may permit several outcomes, so a difference alone does not change `passed`.

`test --native` emits one `native` record for every test and every example, after the
interpreter's: `passed` is `true` only when the native run agrees with the interpreter's;
`skipped` is `true` when it was not run natively (the `K0506` cases), and `passed` is then
`false` — a skipped one never counts as agreeing.

Graph edges identify the declaring manifest, dependency field, one-based line and column,
requested relative path, and selected package. A package's `source_digest` identifies its
own snapshot of candidate source files. The release inventory additionally accounts for
linked dependencies and the compiler's module and item checks. The package lock is
excluded from the snapshot digest. The proof profile record names the input that selected it.
Its `kernels` field names each applicable proof checker. The embedded checker has a build
digest. The Lean checker reports its required version, with its local identity unresolved
until a build probes the installation.

`why` reports an exact path count and shows up to four representative paths by default.
`--all-paths` streams results above 128 paths. The JSON count is a decimal string when
it exceeds the canonical signed integer range. An unknown package yields `K0005`.

Exit status: 0 success; 1 refused/failed; 2 usage; 3 infrastructure unavailable or
inconclusive (never a verdict on the program); 4 `verify`: source-proof replay passed.
`run`: the program's status, or 101–105 for a fault (as the checked native build).
`prove` and a refused `build --release` exit 3 when every obligation that is not proved is
open for reason `inconclusive` (and 1 as soon as one is open for another reason).

### Other decisions

- **Verifier inputs.** The certificate, policy and presented artifact must resolve
  to regular files. Before loading evidence, `verify` checks that the directory
  contains exactly the selected objects. On Unix, enumeration, reads and writes
  use the same open bundle directory for each operation. Individual files are
  opened without following symbolic links and readers check the file type on
  the opened descriptor. The verifier enforces the profile limit on each
  object before and during the read (1 MiB for native proofs, 128 MiB for Lean).
  The verifier compares the presented artifact in chunks of at most 256 KiB.
  The rebuilt length bounds the read, plus one byte to detect trailing data.
- **Library release.** The artifact is the exact canonical Core used for proof
  generation. The producer resolves the sources a second time and checks the inventory
  and bytes. The verifier regenerates them and checks all evidence independently.
  Each dependency contributes its own policy over its module closure. The lock records
  each dependency's source tree. See chapter 05 §3.1 for the certificate fields.
- **Reproducibility at binary release.** `build --release` builds the release C twice
  under the same recipe in separate directories. The producer keeps the first
  artifact and compares the second in chunks of at most 256 KiB. Both builds
  must agree on size, digest and every byte. `codegen.reproducible` and
  `Facts::rebuild` record the result. `verify` uses its own rebuild.
  Both commands check the native output against the size and digest measured
  by the backend. On Unix, the private work directory is created with mode
  0700 and native output reads reject symbolic links at the final component
  and require regular files.
- **`--locked`** compares the complete regenerated lock *before proving*, with each entry's
  proof the one that will be attempted (script digest or `portfolio/ukehi_auto/1`); an open
  obligation then refuses the release anyway. `--locked` never writes the lock.
- **A release never rewrites sources.** A stale script that is accepted again keeps its
  header in a release (a rewrite would change the certified source tree); `kamotsu prove`
  rewrites it. Release and prove (without `--item`) rewrite `Kamotsu.lock`.
- **Ledger first.** A release with a non-empty ledger is refused before proving (`K0302`).
- **Evidence lookup.** The advisory key binds the proof library, portfolio, generated
  base, obligation ID and exact script. A native backend edit can reuse a proof term.
  Saniwa replays each hit. Locks and certificates still bind the full toolchain build.
- **Evidence production** runs up to `KAMOTSU_JOBS` (default min(4, CPUs)) sandboxed
  workers in parallel. Saniwa groups up to 16 fixed tactic wrappers or replay
  requests per worker to share immutable imports. Results stay in goal order. Every
  status comes from a fresh Saniwa replay of the bytes that are kept. `saniwa::produce`
  replays the evidence it exports before returning it and returns that replay's audited
  axiom set (`saniwa::Produced`); `kamotsu prove` uses that verdict for freshly produced
  evidence instead of replaying every goal a second time (`ProveOptions::replay_produced =
  false`). `build --release` (the default, `true`) replays freshly produced evidence again,
  from the bytes it bundles; cached evidence is always replayed (`saniwa::check_many`);
  `verify` replays every bundled object, with no cache and no production.
- The host gives each producer step 120 seconds by default. For expensive proofs or a busy
  host, set `SANIWA_PRODUCER_SECONDS` to a whole number from 1 through 1800. Invalid values
  use the default. This leaves sandbox startup probes, evidence identity and replay unchanged.
- **Inconclusive is not a failed proof** (ch. 04 §1.2, §7). A producer stopped by Saniwa's
  host watchdog (`W0012`), a sandbox that cannot start (`W0005`) and a replay that cannot
  finish (`W0008`) leave the obligation `open` for reason `inconclusive`: the status line, the
  `K0201` diagnostic and the `obligation` record say so, and `prove` or a refused release
  exits 3 when that is the only reason. The lock never records such an attempt as a failure:
  the obligation keeps the entry of the lock on disk when that lock was written by this
  toolchain for the same goal digest (otherwise it is recorded as not yet proved, as an
  unattempted one would be).
- **`prove --item <module::item>`** rewrites only that item's entries of the lock on disk
  (ch. 05 §4). With no lock on disk there are no other entries to keep, and a lock lists
  every obligation of the package, so it writes the *complete* lock — what a full `prove`
  that proved only that item would write: the item's entries from this run, every other
  obligation recorded as not yet proved (no `proof`) — and says so in a status line. An
  unreadable lock on disk stops `--item` (a full `prove` replaces it).
- **A rejected generated module says why.** When the generated definitions or goals fail
  trusted elaboration, Saniwa's `W0003` carries the frontend's messages as notes
  (`MakotoPkg/Defs.lean:<line>:<column>: <severity>: <text>`, bounded) in terms of generated
  names; `build_base` adds which source item each is about (Ukehi's name map), and when the
  fixed termination procedure (`makoto_decreasing`) rejected a recursive spec function it
  says so, names the function and its `termination` obligations, and points the diagnostic
  at the function's source. `prove`, `build --release` and `verify` print it.
- **Example records** are made for every public, non-test, non-intrinsic exec function.
  `exempt = "singleton outcome"` when the outcome carrier is statically a singleton and
  there are no negative examples.
- **`test --native`** appends one Core function per case and compiles the suite once in
  checked mode. Each case runs in a fresh process. Arguments use the interpreter's evaluated
  entry values, including calls to specification functions. The harness prints the result
  and every final mutable referent after a marker, traversing arrays in loops. These values
  must equal those checked by the interpreter, as must the program output. Faults must
  match the output prefix, fault identity and exit status. A skipped execution is reported
  as `K0506` and never counts as agreeing.
- **`verify` step 6** evaluates the floor and the policies on the regenerated certificate
  with the presented native record (the native fields are regenerated only at step 7);
  the package policy's *digest* is compared at step 6, its *verdict* at step 8.
- **`audit`** exits 1 for a non-empty ledger or any finding from the requested registry check.
- **`lint`** exits 1 when any lint fires.

## Tests

The checks of this tree are in Makoto and shell. They take the compiler that
`sh toolchain/bootstrap.sh --snapshot` builds.

```sh
seed=target/toolchain/makoto-seed
sh toolchain/package-tests/check.sh "$seed"
sh toolchain/commands/check.sh "$seed"
sh toolchain/check-tools.sh "$seed" nativeproof prove release cgen lint compat
```

A part that the host cannot run says `SKIPPED` with the reason and does not count as passed.

The items below describe the Rust tests of `kamotsu`, `makotoc` and `harae` that came before
these checks. A run of the 42 tests took 12 minutes on a 16-core host with a warm evidence
cache and 28 minutes after a toolchain change had emptied it. A test that needed the pinned
Lean, the Xcode tools of the recipe, Homebrew OpenSSL 3 or a static blst archive was ignored
by default with that requirement as its reason. When it was included, it failed on a host
without the prerequisite (D-83). No test returned early because a prerequisite was missing.

- `src/**` unit tests: identity inputs, package loading on one snapshot (and its refusals),
  atomic publication, verify step 1 and outcome codes, harness generation and rendering.
- `tests/transfer.rs`: `examples/transfer` through check, fmt, lint, test, test --native,
  run vs. checked build, release, verify (accepted), explain, audit, and a second release
  under `--locked` (identical executable, Core and goal list); the stock producer without
  cache twice (identical evidence and Ofuda); the two rejection fixtures (debit before the
  failure return → `postcondition` open, earlier release untouched; same balance twice →
  `E0652`).
- `tests/gate.rs`: the gate-level rejections of ch. 06 §4 (obligation removed → step 4;
  evidence rebound to an inequivalent goal → Saniwa `W0007` at step 5; envelope naming
  another goal → `W0103`; spec changed → step 4; `assume`/`axiom` anywhere → release `K0302`
  and verify step 4; one executable byte → step 7; non-canonical / unknown field → step 1;
  stage, entry point, toolchain and kernel identities → step 4; a native tool identity →
  step 7; `verified_codegen = true` → `O0918` before proving; `io` without the capability →
  `E0701`; stale lock under `--locked` → `K0305` before proving), a stricter verifier policy
  (step 6), and *source-proof replay passed* without the native environment.
- `tests/order.rs`: the order fixture of ch. 06 §5 item 3 (interpreter, checked build, open
  `bounds` obligation ahead of the right-hand side).
- `tests/scripts.rs`: committed scripts (lock records the script digest), a stale script
  retried and its header rewritten, `native_decide` refused by the producer (obligation
  open), an orphan entry (`U0104`).
- `tests/lock.rs`: `prove --item` with no lock writes the complete lock (and with a lock,
  only the item's entries); a committed script that loops forever, with the watchdog
  shortened, is `inconclusive` (`W0012`) in `prove` and `build --release` (exit 3, nothing
  published, the lock byte-identical to the one before); next to a genuinely open
  obligation the same run exits 1.
- `tests/native_records.rs`: `test --native --message-format json` gives one native record
  per test and example, with `passed` and `skipped` (a `K0506` example).
- `tests/soundness.rs` rows 13–15 assert the admission failure from the tool's own `W0003`:
  Lean's message (the termination procedure, on the raw judgment, and nothing else), the
  note naming the recursive spec function, and the diagnostic's source location.
- Environment: `KAMOTSU_JOBS`, `KAMOTSU_EVIDENCE_CACHE` (the tests share one advisory cache
  under the cargo tmp dir; the determinism test turns it `off`), `KAMOTSU_KEEP_TEST_DIRS`;
  Saniwa's test-only `SANIWA_TEST_WATCHDOG_MS` can only shorten the configured producer
  deadline in `tests/lock.rs`.

## For the other six acceptance packages

Survey of 2026-12-01 on copies of the front end's fixtures
(`crates/makoto-front/tests/packages/<p>`, no scripts, portfolio as it was then — another
engineer is tuning `ukehi_auto`): `kamotsu test` and `kamotsu test --native` pass and agree
on all six; `kamotsu prove`:

| Package | Obligations | Closed by `ukehi_auto` | Open (all `no_evidence`, W0006) |
| --- | ---: | ---: | --- |
| search | 53 | 53 | — |
| codec | 52 | 50 | `codec::encode_decode#d.lemma.1`, `codec::decode#s8.postcondition.1` |
| fill | 54 | 54 | — |
| divrem | 42 | 38 | `divrem::truncation#d.lemma.2`, `#d.lemma.3`, `divrem::rem#s11.div_zero.1`, `divrem::rem#s13.postcondition.1` |
| mask | 11 | 11 | — |
| ledger | 77 | 73 | `ledger::sum_update#s2.assert.1`, `#s4.assert.1`, `#d.lemma.1`, `ledger::@example1#d.example.3` |

To bring one up: copy it to `examples/<p>`; add the `[verification]` table (see
`examples/transfer/Kamotsu.toml`); `kamotsu check`, `fmt --check`, `lint`, `test --native`;
`makotoc obligations` lists ids and goal digests, `kamotsu explain <id>` the binder and
hypothesis names, `kamotsu prove --export <dir>` the open goals; write
`proofs/<module>/<item>.proof` entries (`-- @goal <id> <digest>`); `kamotsu build --release`
then `kamotsu verify target/release/<p>.ofuda target/release/<p>`. Put the rejection fixture
in `crates/kamotsu/tests/` as a mutation of a copy (see `tests/transfer.rs`), so the lock is
regenerated and a stale lock never counts as the refusal.

## Spec questions

1. **What the build digest identifies** (ch. 05 §6.2 `toolchain.build`, ch. 06 §3) is not
   defined. Reading: the toolchain's source inventory plus the compiler version (above).
2. **Where `codegen.reproducible` comes from** at release time is not stated. Reading: two
   builds under the recipe in separate directories, compared byte for byte.
3. **`--locked` vs. production.** The lock records the proof that *proved* an obligation;
   before proving, only the intended proof is known. Reading: compare with the intended
   proofs first (fail fast); unproved obligations refuse the release anyway.
4. **Stale scripts in `build --release`.** Ch. 04 §5 says `prove` rewrites the recorded digest;
   a release that did so would certify bytes other than the ones on disk afterwards.
   Reading: a release never rewrites sources.
5. **`kamotsu explain` "status"**: explain replays nothing; it reports what the lock records
   for the regenerated goal digest (or that the entry is stale/missing) and says so.
6. **"Public exec function"** for example records and the strict policy: tests are excluded
   (they are not part of the interface). Reading recorded; `main` is included if `pub`.
7. **`kamotsu verify` and the lock**: verification does not read the lock (the snapshot
   reads it, nothing uses it).
8. **The acceptance triple's policy digest** is the verifier policy's (`--policy` file or the
   built-in strict policy), resolved as `ofuda::Policy::digest`.
9. **A native tool identity that differs at step 7.** Ch. 05 §7.3 says a verifier whose tools
   do not match the recorded identities "can complete only the source-proof replay"; ch. 06
   §4 says an edited tool identity MUST be *refused* by step 7. A verifier cannot tell an
   edited record from a different host. Reading: refused (exit 1), and the diagnostic says
   that steps 1–6 passed and that the native checks could not be completed here. The
   *source-proof replay passed* outcome is reserved for a verifier with no native tool
   environment at all.

## Requests

1. **Root `Cargo.toml`**: add `kamotsu = { path = "crates/kamotsu" }` to
   `[workspace.dependencies]`. `makotoc` uses the pipeline library through a direct path
   dependency until then (the brief asks `makotoc` to call it).
2. **saniwa**: installed toolchains resolve the tool-owned Lean directory from the
   executable's installation prefix. See *Where the Lean libraries are at run time*.
3. **saniwa**: `Toolchain::proof_library_sources() -> &[(&str, &[u8])]` (or a digest) so that
   Kamotsu does not embed a second copy of the proof library to compute `proof_library`.
4. ~~**saniwa**: `produce` replays the evidence before returning it but drops the verdict;
   returning the audited axioms would save one replay per goal.~~ Done: `saniwa::Produced`;
   `prove` uses it, a release still replays (see *Evidence production*).
5. **saniwa / proof library**: a failed `ukehi_auto` reports "left an open goal" as an error,
   not as `Tactic.unsolvedGoals`, so `W0006` carries no residue and `prove --export` has none
   to pass on. Surfacing the portfolio's own failure message as a residue note would help.
6. ~~**saniwa**: when provisioning compiles the pinned library and Lean fails
   (`W0002 pinned library generation failed for Makoto/Proof/Auto.lean`), the Lean messages
   are dropped; including them (as notes) would make a broken library edit diagnosable.~~
   Done: `W0002` (library and Lake build) and `W0003` (generated modules) carry Lean's
   messages as bounded notes.

## Defects found

None that blocks `examples/transfer`. Observations recorded for the owners:

- (saniwa, provisioning) The first run of the Rust tests of `saniwa` failed in 4 base tests with
  `W0002 pinned library generation failed for Makoto/Proof/Auto.lean`: the test binary had
  been compiled while `formal/lean/Makoto/Proof/Auto.lean` was being edited by another
  engineer, and the embedded copy did not compile. A rerun after the edit passed. Not a
  defect of Saniwa's logic; see request 6.
- (ukehi, cosmetic) In the name map a value equation and the well-formedness fact that
  follows it carry the same origin text (`explain` shows e.g. `h6: s3: temporary 1 = …` and
  `h7: s3: temporary 1 = …`, where `h7` is the range fact of `t1_0`). Not a soundness issue;
  "range of temporary 1" for the second would read better.
- (makoto-cgen, not a defect) For `transfer`, the checked and the release executables are
  byte-identical: every runtime check of the checked build is provably dead and clang
  removes it. Expected; worth knowing before reading anything into equal digests.

<!-- milestone 8, package B: frozen closures and `test --bounds` -->
## Frozen closures and `test --bounds` (milestone 8, package B)

Reference: `kotowari/05-toolchain.md` §2.4. Decisions D-120 to D-128.

Crate-internal API for packages C (`compat`) and D (preview labels):

```rust
// crate::package::frozen
pub(crate) type CapturedGraph = graph::Graph;
pub(crate) struct Frozen { pub closure: ClosureRecord, pub id: Digest, pub graph: CapturedGraph }
pub(crate) fn freeze(dir: &Path, subject: Option<&str>) -> Result<Frozen, Diagnostics>;
pub(crate) fn project(lock: &SourceLock, objects: &Path, subject: &str) -> Result<Frozen, Diagnostics>;
impl Frozen {
    pub(crate) fn new(graph: Graph) -> Frozen;                                // record and identify
    pub(crate) fn compile(&self, control: &Path) -> Result<Package, LoadError>; // ordinary linked compilation
    pub(crate) fn owners(&self) -> BTreeMap<String, Owner>;                  // per-owner manifest facts
}
pub(crate) fn compile(control: &Path, graph: Graph) -> Result<Package, LoadError>;
pub(crate) struct ClosureRecord { pub root, pub kind: Kind, pub version, pub nodes: Vec<ClosureNode> }
impl ClosureRecord { fn of(&Graph) -> Self; fn canonical(&self) -> String; fn id(&self) -> Digest }
pub(crate) struct Owner { version, kind, granted, policy, strict_dependencies, public_edges, modules }
// ofuda
impl VersionRange { pub fn floor(&self) -> Option<String> }
// crate::bounds (public)
pub struct Options { pub index: Option<PathBuf>, pub expect_index: Option<Digest>, pub pins: BTreeMap<String, String> }
pub fn run(ctx: &Ctx, options: &Options) -> i32;
// crate::commands::test
pub fn bounds(ctx: &Ctx, options: &crate::bounds::Options) -> i32;
pub(crate) fn loaded(ctx: &Ctx, pkg: &Package, native: bool) -> Result<(), Stop>; // the loaded-package portion of `test`
```

`freeze` returns each refusal as one `K0003` diagnostic whose message is the reason, and
keeps the code of a front-end or manifest diagnostic, with its location moved into a note
(`at path:line:col`). A caller that needs `K0010` wraps it with the side and the path.
`compile` clones nothing from disk: it compiles the captured buffers. `control` becomes the
package root when the closure came with a source lock; a projection has none. `freeze`
refuses any path in or under `objects/<64 lowercase hex digits>`, applies
`sources::check_store` to the store of a pinned lock before capturing the whole root, and for
a subject reads the lock without its layout check when it is format 3 (no editable manifest
is needed) and with it otherwise. `project` first checks, from the lock alone, that the lock's
edges reach the subject from its root or a format 3 editable package; every lookup in the
lock is checked, so an inconsistent in-memory lock gives a diagnostic. The package scan reads
`Kamotsu.lock` wherever a package has one; those bytes are in no closure identity, and only
the root's are used, by `test --bounds` for admission.

The bounds solve is the ordinary resolver with `registry::Release::Bounds`
(`sources/registry.rs`); `Index::solve` takes the release rule and `Index::resolve`, the
update form, remains for the unit tests. In bounds mode a locked package's exact starting
release stays a fresh candidate even when yanked, and `search` refuses a completed selection
that keeps a yanked release that neither the root hold nor a path hold (a path declaration
reaches it and neither a root range nor a pin does) keeps; `Release::Named` is unchanged.
`sources/bounds.rs` opens the index for the active lock and runs `resolve_editable` (format
3) or `resolve_registry` (format 2) offline. `Graph` derives `Clone` and gains `retain`, so a
case clones the frozen editable buffers instead of reading them again; a format 2 case
rebuilds its graph with `SourceLock::checked_pinned_graph`, which takes the root proof lock
bytes captured with the closure instead of reading `Kamotsu.lock`. A `--pin` naming an
editable package is a start error (`K0003`), as is an active lock whose records are not all
in the index. Case locks are published with `std::fs::hard_link` from a staging directory,
so no run replaces a file another run published; the run identity binds the closure, the
active source lock's digest, the index, the root proof lock, the toolchain build and the
pins. A missing Git executable fails a case at `resolve` with exit 1, as for `fetch`;
status 3 is for unavailable proof or native infrastructure reported by check and test.

| kind | fields |
| --- | --- |
| `bounds_case` | `case` (`one`/`joint`), `package` (null for `joint`), `floors` (forced package → floor or null), `lock` (digest of the written file or null), `lock_path` (null when unsolved and for a root without a source lock), `stage` (`floor`/`resolve`/`check`/`test`/`done`), `passed`, `reason` |
| `bounds` | `root`, `run` (hex), `index` (digest or null), `cases` (count), `passed`, `closure` (frozen closure identity) |

Codes: `K0508` (no usable floor; a note gives a yanked or absent release and the case),
`K0509` (no selection, or the case lock cannot be recorded), `K0510` (failure at `check` or
`test`). `kamotsu explain K0508` … `K0510` describe them.

Tests:

- `src/package/frozen.rs`: one identity for projections from format 2, format 3 and another
  index with mirrored pins; equal source digests and identity for an editable directory and a
  format 1 pinned object with equal compiler-read files (and through `freeze` of the control
  directory and of a subject); relocation; a changed transitive source, version, policy,
  owned module or edge, and every record field, each move the identity; strict decoding;
  refusals (URL, bare coordinates, file, object-store entry, manifest beside a pinned lock,
  registry edge without a selection, unsupported edition, subject without a lock, editable
  or absent subject, a changed object byte); a subject the lock's root does not reach, with
  no object opened; a lock without the subject's version or edge table; paths in and under
  an object store entry with and without a lock; a symlinked object store; a format 3
  subject without the editable manifest.
- `src/sources/registry/tests.rs`: the bounds holding rule, yanked releases skipped, an
  unreached pin ignored (and still refused by an update), a path-held package without a
  starting binding, a held root, a path edge found after a fresh choice, and a yanked
  starting release kept exactly where a path holds it in either name order (an update
  holding it is unchanged).
- `src/bounds.rs`: a published case lock is never replaced; concurrent publications have
  one winner.
- `ofuda` `names::tests::range_floors_are_inclusive_declared_endpoints`: every row of the
  floor table, conjunctions that do and do not match, values beyond `u32`, parse errors.
- `tests/bounds.rs`: `norito_sha2_floor_matrix::{editable_root, pinned_root}` (the matrix
  of §11.6 in both modes, lock files parsed, both active locks byte-identical, relocation
  keeps the closure, the run and every case lock); `floor_forms_and_conflicts::{range_rows,
  absent_and_yanked_floors, conflicting_diamond_and_joint_only_conflict,
  failed_proof_after_resolution_with_a_fixed_pinned_root,
  empty_range_set_replays_the_active_selection, path_only_bindings_and_case_files (with an
  editable name given as `--pin`), the_run_names_the_active_selection,
  a_pinned_case_uses_the_proof_lock_captured_with_the_closure}`.
<!-- end milestone 8, package B -->


<!-- milestone 8, package C: compatibility certificates -->
## Compatibility certificates (milestone 8, package C)

The command, qualification rules, certificate layout and exit statuses are specified
in `kotowari/05-toolchain.md` §2.5. Decisions D-130 through D-139 and D-149 through
D-151 describe the rules. The update preview calls the following crate-internal function.

```rust
fn label(old: &Frozen, new: &Frozen, cert_dir: &Path) -> Result<Labeled, Diagnostic>;
```

`Labeled` contains `label: Label`, `certificate: Option<Digest>` and
`reason: Option<String>`. `Label` has three values, `CertifiedCompatible`,
`CertifiedIncompatible` and `Unchecked`. The pair is oriented. Reversing it
requires a separate comparison.

`compat/surface.rs` merges the typed findings with `package-kind`, `module-owner`,
`grants`, `declared-effects`, `strict-dependencies`, `public-dependencies`,
`alias-exposure` and `policy/<field>` findings. The package facts use
`(owner, "", fact, "manifest")` as their key. The synthetic library entry is excluded
from this surface. The linked proof program still has an entry for Core validation.

Green requires full ordinary replay on both sides. Compiler admission and source
policy apply per package with the compiler's dependency scopes. The consuming
root's policy also sees the entire linked closure. The table lists those facts
and the checks that protect a passing client.

| Policy field or check | Dependency facts read by a client | Compatibility rule |
|---|---|---|
| `minimum_stage` | Installed assurance stage | Same toolchain, per-owner profile qualification and `policy/minimum_stage`. |
| `kernels` | Installed replay kernel | Same kernel on both sides. Every owner's allow-list must admit it. |
| `public_contracts_in_spec_files` | Linked public non-test executable functions without a spec-file declaration | An empty OLD outside set stays empty. Each owner also qualifies. |
| `positive_examples` | Replayed positive examples of each linked public non-test executable | NEW meets OLD's minimum and each retained function's count. |
| `negative_examples` | Replayed negatives of those functions without a singleton exemption | Same checks with exempt functions excluded from the floor. |
| `review_attestations` | A decrease weakens the release policy | Compare each owner. Release and verification separately check the signed subject. |
| `reviewers` | Not dependency-observable. Verifier-only allow-list with no source predicate | No source comparison. |
| `capabilities` | Union of granted, used and reachable capabilities. Used includes private and test declarations, reachable is a subset | Per-owner `grants`, `declared-effects`, `policy/capabilities` and compiler qualification. |
| `rebuild` | Not dependency-observable by source checking. Release reads the root artifact's rebuild outcome and reproducibility flag | Release verifies reproduction separately. |
| `families` | Statuses of every linked obligation in each required family | Full ordinary replay and `policy/families`. |
| `sequential_only` | Source execution is sequential, including loops the backend can schedule in parallel | Both front ends enforce the same language. `policy/sequential_only` preserves the declared requirement. |
| `verified_dependencies` | The resolved dependency closure | Both closures are compiled and fully replayed. `policy/verified_dependencies` preserves the requirement. |
| `verified_codegen` | No dependency source fact. S0 always refuses this request | Per-owner static and compiler qualification. |
| `empty_ledger` | All assumptions in the linked closure | Both ledgers must be empty. `policy/empty_ledger` preserves the requirement. |
| `unproven_assumptions_requested` | No source fact. Requesting unproven assumptions always fails at release | Per-owner static qualification. |
| `evaluate` | Compiler and specification facts, family statuses, assumptions and release reproduction | Qualification, full replay and empty ledgers cover the source predicates. Release checks native reproduction. |
| `compiler_reasons` | Stage, kernel and the union of the three capability sets | Same profile, grants and declared-effect subsets. |
| `specification_reasons` | Outside set, example records, exemptions and proved IDs | Apply OLD's attained policy to NEW's records after full replay. Empty domains have unbounded floors. |
| `static_refusals` | Each owner's verified-codegen and unproven-assumption requests, minimum stage and empty kernel allow-list | Both sides run static qualification for every owner before green. |
| `check_compiler_profile` | Root's linked capabilities and every dependency's separately compiled capability sets and policy | Run the same check during qualification and preserve per-owner grants and declared effects. |

On semantic red, `old` covers all ordinary rows. The `new` rows cover
specification functions, refinement types, constants and function and lemma
declarations. A `refutation` row replays the closed violation of a public rule.
Structural red needs only the two front ends and can issue with an open OLD obligation. Unknown
publishes nothing. Issuance and replay both regenerate the source-substitution
baseline and native proof bases from the requested inputs.

Each optional ensures-equivalence proof covers the whole function, including all
definedness goals. A green record either supplies that complete group or lists the
function in `narrowed`. Replay checks the stated coverage using only the supplied
evidence. Issuance tries public failures in key and goal order. A red replay verifies
the selected witness, without running a second search for other witnesses.
`KAMOTSU_COMPAT_NO_SEARCH=1` disables production for offline replay tests.

A crash before rename can leave `DIR/run-<pid>-<n>/`. Readers never consult it.
Conflicting contents at the certificate digest block issuance with exit 3 until
the named directory is removed. The inventory is exact, so a Finder `.DS_Store`
inside a certificate invalidates it. At pair level it is ignored for candidate
selection and counts toward the 4,096-entry scan limit.

`K0010` names an input refusal, `K0011` a root name mismatch, `K0209` an established
break, `K0210` an open comparison and `K0211` a rejected certificate or conflict
between valid verdicts. The `compat` JSON record carries the directional digests,
the decision and its details. Input and certificate refusals emit diagnostics.
<!-- end milestone 8, package C -->

<!-- milestone 8, package D: compatibility labels and update policy -->
## Compatibility labels and update policy (milestone 8, package D)

Reference: `kotowari/05-toolchain.md` §3.1, "Compatibility labels and update policy".
Decisions D-140 to D-148 and D-154 to D-158.

Everything is in one delimited block at the end of `src/sources/commands.rs`; the update
paths call it just before `conclude`:

- `compatibility(old, new, objects, proposed, label)` makes the rows. It walks the names
  that both selections hold, pinned or editable, and makes a row when the Git pin or the
  registry version differs, or when the name moves between a pin and an editable
  directory. A pinned side is `frozen::project(lock, objects, name)`; a proposed editable
  side is cut from the proposed mixed graph (`Endpoint::editable`: the reachable nodes, the
  root renamed, `Graph::retain`, `Frozen::new`); an earlier editable side and a side whose
  projection fails are `Endpoint::Unavailable` with a reason. `label` is called only when
  both sides froze, and its error (`K0211`, conflicting verdicts) stops the update. The
  update passes `crate::compat::label` with the certificate directory.
- `require_certified(root, roots)` reads `[updates]` from the captured `Kotowari.toml` of
  the consuming root with `ofuda::policy::parse_update_policy`: the starting and the
  proposed root node, each named by its endpoint, when a pinned root moves (OR), the one
  root node otherwise. It returns a `Requirement`: the span of the first
  `require_certified = true` key, old before new, with its endpoint, in a source map that
  names the file `Kotowari.toml`. A parse error is returned as its own diagnostics.
- `Gate { rows, policy }` writes `compatibility`, `require_certified` and `apply_allowed`
  into the review (`Gate::record`) before the digest, and gives one `K0012` per refused row
  at the deciding span (`Gate::refusals`). The span stays out of the record and the digest:
  it decides nothing that `require_certified` does not.
- `conclude` hashes `["makoto.source-update.v3", review]`. With `--apply` it compares the
  digest first, then refuses with the `K0012` diagnostics before `install`.
- The update functions return `Stop`: a message (reported as one `K0003`, as before) or
  diagnostics with their source map, which keep their codes and locations. The editable
  loader's `LoadError` converts to the latter, so an invalid `[updates]` of an editable
  root reports what `check` reports. `update_from` reports them.
- `proposal` (outside the block) computes `introduced` and `dropped` over the complete
  selections, pins and editable names together.

A refused or previewed pinned update leaves the objects resolution acquired in `objects/`
(D-154). For a pinned root, the proposed release's `Kotowari.toml` is checked by the pinned
package loader while the proposed lock is resolved, which still folds its diagnostic into
a `K0003` message; `require_certified`'s own parse error is reached only by a file the
loader did not check.

`main.rs` treats a bare `help` as the help command only in the command position, so that
`--cert-dir help` is a directory (D-155).

`--cert-dir DIR` is parsed in `main.rs` (its own delimited arms) and passed to
`update_from`; without it the directory is `CERT_DIR`, `target/kamotsu/compat/v1` under the
control directory. Package C's `compat` publishes there by default; if C names that path
in a constant of its own, the two must stay equal.

`ofuda::policy`: `UpdatePolicy { require_certified, declared }` (`declared` is the span of
the key), `parse_update_policy(text, file)`
(the whole file must be a valid package policy), and `[updates]` accepted by
`parse_policy` for the package role without touching `Policy`, refused for the verifier
role with `O0202` (`ofuda::codes::UPDATES_IN_VERIFIER_POLICY`).

| kind | fields added |
| --- | --- |
| `update` | `compatibility` (sorted `{package, old_version, new_version, from, to, label, certificate, reason}`), `require_certified`, `apply_allowed` |

Codes: `K0012` (`update requires certified compatibility for {package}: {label}`, at the
deciding `require_certified` key; notes: the two closures, the reason of an unchecked row,
the deciding endpoint when a pinned root moves, and that nothing was installed), `O0202`.
`kamotsu explain K0012` describes it.

Tests:

- `src/sources/commands.rs` `compatibility_tests`: rows for exactly the changed common pins
  of two format 1 locks (a version move, a README-only repin with one closure, a moved
  root), each side equal to `frozen::project`, the labeler called once per row with that
  pair, no row for an introduction or a removal; a labeler error propagates unchanged and a
  side that cannot be frozen is unchecked without calling it; the gate, its `K0012` text and
  location; the deciding endpoint of a moving root, and an unknown key, an integer and a
  non-UTF-8 file located (`the_deciding_endpoint_and_an_invalid_table_are_located`).
- `ofuda` `policy::tests::{the_updates_table_is_not_package_policy,
  a_verifier_policy_with_updates_is_refused}`.
- `tests/compat_labels.rs`: `forced_moves_and_a_downgrade_get_rows_with_both_closures`,
  `both_legs_of_a_registry_editable_transition_have_a_row` (neither leg introduced or
  dropped), `catalog_repins_have_rows_and_a_moving_root_takes_either_endpoints_policy`
  (the endpoint note), `require_certified_refuses_the_apply_before_install` (the store
  gains only named objects),
  `a_digest_previewed_in_another_control_is_refused_without_writing_a_lock`,
  `a_certificate_directory_named_help_is_an_operand`,
  `an_invalid_updates_table_keeps_its_diagnostic`; and, with certificates from `compat`,
  `preview_replays_actual_pair` (an incompatible and an unchecked row refused, located, in
  JSON and human output) and
  `a_certificate_over_another_transitive_selection_leaves_the_pair_unchecked`. Every
  `K0012` these tests see is checked at `Kotowari.toml:3:1`.

Review coverage. The labels were reviewed against real certificates for forced moves,
downgrades, same-version repins, both transition directions and a certificate over a wrong
transitive selection. Conflicting valid verdicts are tested only through the injected
labeler, because a sound issuer cannot produce them. A certificate issued by another
toolchain build is covered by a changed `toolchain` field in replay, not by a second build.
<!-- end milestone 8, package D -->
