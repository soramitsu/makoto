# Writing a services library

Rules for agents adding or repairing libraries for the Niue Pay middleware port
(the Rust services in `../../niue-payments` rewritten in Makoto 0.2). Several
agents work in sibling directories of this checkout at the same time.

## State on 2026-12-23: read this before anything else

Every lane was stopped by the usage limit on 2026-12-19 at about 15:12. What
changed afterwards was not done by a lane, so your memory of your package and
the older sections of its `NOTES.md` describe 19 December, not the files.

- On 2026-12-20 the owner reviewed, edited and committed the whole port.
  niue-payments master `500bbf7`, `6fd397f` and `dc5a319` track everything
  under `niue-makoto/services`, and makoto master tracks the plain-directory
  libraries. Later owner commits changed `services/core` (12-22) and
  `services/tools` (12-23). New packages you may not know: `fi_bank/calendar`,
  `fi_bank/startup`, `fi_bank/layout`, `fi_retail_state/{records,policy,wire}`,
  `core_fees/store_io/snapshot`.
- `services/FINISH-PROMPT.md` no longer exists. The owner's record is
  `services/README.md` and `services/NIUE-MIGRATION.md`; the standing rules
  are the list below.
- Start by reading your package from disk. `GIT_OPTIONAL_LOCKS=0 git
  --no-optional-locks log --stat -- <your directory>` shows what the owner
  changed. Staging copies (`next/` and the like) were moved under `target/` on
  12-20 and may be stale or broken (fi_bank's is): compare before you use one.
- Both main repositories are clean, and the owner's other sessions commit in
  them every day. Your work stays as working-tree changes (modified or
  untracked files) for the owner to commit. Never run a git command that
  writes in a main repository: no `add`, `commit`, `stash`, `reset`,
  `checkout`, `restore`, `clean`, `rm`, `mv`, `merge`, `rebase` or `push`.
  Before you edit a tracked file run `git status --porcelain -- <file>`
  (read-only form as above): a modification that is not yours belongs to
  another session, so leave the file and tell the coordinator.
- Owner's files, never edited by a lane: `sources.toml`, `checkout.py`,
  `test_checkout.py`, `README.md`, `studies/`, `REVIEW/` and
  `patches/ports.toml` in this directory. `ports.toml` records the sha256 of
  each patch file: when you regenerate a patch, write its new sha256 in your
  `NOTES.md` under "For the owner".
- h2's module `frame` has been `h2_frame` since 12-20, so the K0003 collision
  with norito (below) is gone. `flow`, `huffman`, `hpack` and `conn` kept
  their names.
- The services directory has the instruments for re-checking: `pinned-run.py`
  (one package on recorded library revisions), `verify-all.py` with
  `verify-all.toml` (every supported check, 181 entries on 12-23),
  `module-names.py` and `test_verify_logs.py`. When you add or move a check,
  fix its entry in `verify-all.toml` and say so in your report.
- **The Rust moved, and the port follows it.** The port started from
  niue-payments `d3111b8` (12-19) and Iroha `db4e1e46`. Since niue-payments
  `a0dee4c` (12-21, "Migrate Niue builds and release checks to Iroha ABI 34")
  `rust-sibling-pins.env` pins Iroha `8ad73c5c`, `niue-core` and the FI
  backend enable the feature `iroha-account-commitments` by default, and
  `taira-network.json` selects a network whose accounts are commitments
  (norm version 2). At `8ad73c5c` an `AccountId` is a 50-byte commitment, a
  signed transaction carries an authority witness, `NewAccount` has a
  controller and the multisig layouts changed (lane A's comparison, 12-23).
  Kasumi's pin `ec0e5db0` did not change. So: the specification is the Rust
  at niue-payments HEAD and Iroha `8ad73c5c`. Between `d3111b8` and HEAD the
  Rust services changed in `niue-core/src` (34 files) and
  `niue-fi-core/backend/src` (16 files); the gateway and the vault did not.
  Before you rely on a Rust file, read `git diff d3111b8 HEAD -- <file>`
  (niue-payments) or `git diff db4e1e46 8ad73c5c -- <path>` (the Iroha
  checkout), read-only, and say in NOTES which revision each ported piece
  now matches. Modules already verified against `db4e1e46` are kept as they
  are, not deleted or changed in meaning: the commitment forms are added
  beside them, and whether the old forms are removed is the owner's call.
- Landings that were staged and held on 12-19, with their state on 12-23:
  `jsonwebtoken` B2 (landed 12-23 19:26:45, see below) and
  `kasumi_client` profile loading (landed 12-23 23:23:51 together with
  `tonic`; its staged runs all passed, no run in place yet: read its
  `NOTES.md` before you quote a figure).
- **Landed 12-23 between 23:23 and 23:27, working-tree changes, no compiler
  run in place yet:** `tonic` and `kasumi_client` (new package
  `kasumi_client/files`, which needs `fs`; new modules `kc_profile`,
  `kc_snapshot`), and in the services `fi_store`, `fi_auth_state` (envelope
  and token modules) and `core_fees` (chain discriminant 369, stored `-0`).
- **Landed 2026-12-23 09:42: `serde_json`'s eight modules.** The lane's text:

  **serde_json grew from 4 to 8 modules on 2026-12-23 09:42**
  (`json_float`, `json_debug`, `json_message`, `json_serde`). They give
  serde_json 1.0.151's exact error texts and positions, " at line L column C"
  included, for request decoders: rule S2 and the recipe are at the top of
  `serde_json/NOTES.md`. No public name or signature changed, but existing
  functions changed behaviour:

  - `json_read::u64_value` and `i64_value` refuse `-0` with `ERR_FLOAT`
    (serde's typed path reads it as -0.0), and give `ERR_FLOAT` for an
    integer beyond u64/i64.
  - `u128_value` refuses any minus.
  - Integer and string error offsets moved to serde's index minus one.

  Where Rust reads a stored body through `from_value`, `-0` is 0, so a
  package that relied on `u64_value` reading `-0` as 0 must now accept the
  exact token `-0` itself: kyc_vault (`vjson`, `vreq`, `vresp`), core
  (`core_encode` `policy_read_inner`) and operator_gateway (`gw_json`
  `need_u64`/`need_u32`/`need_i64`). The list per consumer, with file and
  line, is "What each known consumer must change" in `serde_json/NOTES.md`.

  The longer module list moved every consumer's type numbering. A package
  without padding may meet C0712 (`mk_s128` above).

  Landed by the coordinator with the lane's `target/land.sh` (11 files replaced, backups in
  `serde_json/target/backup/pre-land`; 11 added). The coordinator's in-place run afterwards
  (frozen compiler, logs in `serde_json/target/logs/landed`, all nine steps exit 0): check
  4,871 obligations; 256 of 256 native, none differing; oracle self-test 392 expectations and
  810 prefix checks; message comparison 55,360 records, 0 differences; typed decoding
  207,955 of 207,955 records agreeing, 651 known answers.

- **Ready 2026-12-23: `norito_json`** (Norito's JSON validator; rewritten by its
  lane today, modules `njson_validate`, `njson_fault`, `njson_number`,
  `njson_keys`, `njson_lex`, and the error text in the separate package
  `norito_json/message`). `njson_validate::decide(text, root_depth)` is proved
  equal to the grammar predicate `accepts` unless an allocation fails;
  `validate(text)` is one-sided (true only for accepted text). Exact calls per
  service are in its NOTES, "For services". Coordinator's run at 18:50 (frozen
  compiler, through the limiter): check 1,805 obligations; 119 of 119 native;
  `message` check 4,809 and 303 of 303 native; driver build 4,844;
  `conformance/compare.py`: 15,899 texts, 4,258 accepted, 0 different
  decisions, 0 different error texts, all 22 error classes reached, 25 wrong
  references all reported. The reference is a Python reading of the Rust at
  `8ad73c5c`: nothing was compared with the Rust itself. It cannot fill
  core_fees' `pending_norito_json_message` (a typed decode in the Rust).
- **Landed 2026-12-23 19:26:45: `jsonwebtoken` B2** (a verified signature and
  a passed claim check are now values that only the library can make). No
  compiler was reading the library at that moment. A run of yours that links
  jsonwebtoken and started before 19:26:45 used the old source; one started
  after it uses B2. By the lane's reading no consumer has to change:
  `ed_key_canonical`, `verify_eddsa`, `verify_es256`, `verify_rs256` and
  `verify_signature` moved unchanged from `jwt_verify` to the new module
  `jwt_sig`; `jwt_verify::Decoded` keeps its 15 public fields and gains a
  private one, so a `Decoded { .. }` literal outside the library no longer
  compiles; new `jwt_sig::Verified` and `jwt_claims::Passed`. The full table
  is in `jsonwebtoken/NOTES.md`, "Renames and signature changes". The lane's
  `check` of the six consumers on scratch copies passed (fi_auth 35,890;
  fi_core/service 30,091; core 53,901; kyc_vault/service 35,234;
  operator_gateway/service 34,614 and server 37,246); no consumer was built
  or tested natively with it. The coordinator's in-place run (19:27-20:01,
  frozen compiler, own store, logs `target/services-build/coord/logs/jwt-*.log`):
  check 12,637 obligations (714 functions, 703 examples); `test --native`
  726 agree, 0 disagree, 0 not run; driver build 13,460; `compare.py` all
  8,073 records match, OpenSSL cross-check 1,630 agree, 0 disagree, 18
  skipped; `bypass.py` all 19 cases as expected (17 refused); `ct_check.py`
  as the NOTES give it: plain PASS, and `--self-test --only
  sign_core,sig_half_is_zero` PASS, all seven mutations caught
  (`logs/jwt-ct-plain.log`, `logs/jwt-ct-self7.log`). With `--self-test` and
  no `--only` the script stops with "unhandled memory instruction ... ld1.h"
  and prints no verdict: it does not model that instruction. The first native run of
  a consumer on B2 is fi_core's (lane's figures: 2,070 agree, 0 disagree).
  The previous sources are in `target/backup/pre-b2`.
- **Landed 2026-12-23 08:35: the `p256` contract.** `src/p256.mkt` gained the
  spec function `limbs_zero` and `ensures result == limbs_zero(a)` on
  `is_zero_limbs` and `sig_half_is_zero`; no executable statement changed.
  Coordinator's run afterwards (frozen compiler): check 2467 obligations,
  116 of 116 native, no example differing. The previous file is
  `p256/target/backup/p256.mkt.pre-contract`.
- **Every compiler run goes through the shared limiter.** On 12-23 the lanes'
  kamotsu and makotoc processes, 45 to 63 at a time and 3 to 6 GB each, took
  the Mac to under 1 GB of free swap; the owner's builds share the machine.
  Start every command that runs the compiler (check, test, build, emit-core,
  a harness that invokes kamotsu itself) as
  `makoto/target/services-build/slot/run.sh <command> [arguments...]`. It
  waits for one of N slots shared by all lanes (the coordinator sets N in the
  file `limit` beside it), runs the command at nice 10 and returns its exit
  status. Wrap the outermost command only, never nested; a run that only
  drives a built binary needs no slot. One compiler run at a time per lane.
  Never bypass it and never touch the slot directories.
- **Two lanes share `iroha_data_model`.** Lane A (instructions, transactions,
  the commitment account) keeps its working notes in
  `iroha_data_model/target/lane-a/NOTES.md` while lane B (finality, fees) has
  uncommitted edits in the library's `NOTES.md`; a successor reads both.
  Lane B's "Security finding 2026-12-23" at the top of that `NOTES.md`
  (checkpoint trust accepted a spliced checkpoint) is not fixed in the
  committed library until lane B lands it: do not wire
  `finality_proof::trust` into a service before then.
- **The Mac restarted on 12-23 at 11:18,** out of memory and disk, with 27
  lanes running. Every run died and `/tmp` and `/private/tmp` were emptied,
  session scratch folders included. Keep nothing you need there: logs,
  witness stores, staging copies and scripts live under your package's
  `target/`. A log without its final line is a run that died: discard it.
  The limiter now also waits while less than 80 GB of disk is free or more
  than 48 GB of swap is in use ("machine guard" in its output: just wait).
  Disk is part of the budget: remove your own stale staging copies and
  build output under your `target/`, by explicit path, and keep one witness
  store per package.
- **Findings about the Rust itself, for the owner (12-23, by reading; no Rust
  or Kasumi was run).** Kasumi stamps a document with the tenant revision of
  its last write (`kasumi-engine/src/state.rs:4712`; the revision is
  `revision_base` plus the raft log index, `:2102`). Two Rust modules expect
  per-document counters instead, and their tests pass only because their
  in-memory test backends count per document: the KYC vault
  (`kasumi_staged_journal.rs:445` and `:473`, `storage.rs:155` and `:229`,
  `kasumi_recoveries.rs:365`) and FI Core's audit store
  (`backend/src/audit/native.rs:387`, `version != 1`). `store.rs`,
  `fi_push_state.rs` and niue-core's audit store are written for tenant
  revisions. The port reproduces each Rust check as it is; a harness that has
  a Kasumi peer runs both numberings and says which is which. If your Rust
  module compares a document version with a constant or with a counter it
  wrote itself, say so in your NOTES under "Findings about the Rust".
- **`-0` depends on how the Rust reads the number (12-23; read by the
  coordinator in the source the services link, not run).** The services link
  Kasumi's fork `kasumi/vendor/serde_json-1.0.151` with `arbitrary_precision`
  on (`kasumi/Cargo.toml:17`; the reason is in each service's `Cargo.toml`).
  Read the fork with that feature on, never the stock crate without it.
  - Typed from bytes or text (`from_slice::<T>`, `from_str::<T>`, an axum
    `Json<T>`): `parse_integer` (`de.rs:519`) makes `-0` a float, and an
    integer field refuses it. This is what `serde_json::json_read::u64_value`
    and `i64_value` do.
  - Through a `serde_json::Value` (`from_value`, `row.body`, every body
    kasumi-client hands back, anything first parsed as `Value`):
    `parse_any_number` (`de.rs:938`) turns a negative integer text that fits
    i64 into that i64 before any field is read, so `-0` is 0 and an unsigned
    or signed field accepts it. Text with a fraction or exponent, or outside
    both ranges, is kept as text and a typed integer read then parses it with
    Rust's own integer parser (`number.rs:599`) and refuses it.
  For every integer you read: name the Rust route (file and line), make the
  port follow it, and add a `-0` case whose expected value you took from this
  source. fi_store had seven stored-body fields refusing `-0`, and its Python
  reference had the same mistake, so its differential run was silent: a
  reference written from the same reading as the code proves nothing about
  that reading. The landed `serde_json` library has no "through a Value"
  reader yet; say in your NOTES if you need one rather than writing your own
  twice.
- **A slot is for one compiler run, not for a batch (12-23 19:40).** At 19:39
  three of the six slots had been held for 13, 36 and 48 minutes by batch
  scripts wrapped whole in `run.sh`, with 37 runs waiting behind them. Put
  `run.sh` in front of each compiler command inside your script, never in
  front of the script. A comparison script that starts the compiler itself
  may hold a slot if it ends within about ten minutes; otherwise split it.
  Finish a batch that is already running; change the next one. The limit is
  12 since 20:40 (8 from 19:40); the guard waits above 32 GB of swap in
  use. Why 12: the Mac runs at a load of about 240 on 20 cores from other
  sessions, so each compiler gets under a tenth of a core however many
  run, and a run waited 40 minutes for a slot; memory, not CPU, is what
  the limit protects. Expect a run to take ten times its idle duration.
- **A `u128` or `i128` example outside 64 bits fails `test --native` in the
  harness, not in your code (u128 lane, settled 12-23).** With the
  frozen compiler, `example id(18446744073709551616) == ...` passes check
  and the interpreter, and `test --native` exits 1 with K0505, status 102,
  `harness_N#...overflow`: the generated harness casts every integer to
  64 bits before printing it (`crates/kamotsu/src/native/harness.rs:426-445`
  at d5d61bd; fixed at HEAD by fcc555d9, `print_wide`). Keep such a value
  out of an example's result, or compare it inside the example and return
  a bool. The native code itself is right: the lane's program of 42 wide
  values, built by d5d61bd, `bin-s128` and `bin-r12`, checked and release,
  printed the 42 lines of an independent Python reference in all six cases
  (`target/services-build/u128-lane/logs`). With `bin-r12` all 41 harness
  examples agree as well.
- **Machine at 20:45: compiler starts are paused by the guard.** Swap in use
  went from 12 to 50 GB in ten minutes because another session's headless
  Chrome holds 104 GB (not ours; left alone; its session was told). The
  guard lets no new run start above 32 GB of swap, so a queued run waits
  until that process ends. Do not raise the guard and do not work around
  `run.sh`. Over at 20:44: its own session stopped it, swap fell below the
  guard within a minute and runs start again; the limit is 10. The
  coordinator's state is in
  `target/services-build/coord/STATE.md`.
- **Waiting costs nothing.** Start a compiler run in your shell tool's
  background mode, do what needs no compiler, then end your turn: you are
  re-invoked when the run ends. Never poll a log with sleep. Write at most
  one step ahead of what the compiler has checked, and bring NOTES current
  before each wait (what runs, its log, what to do on each outcome).

The owner's standing rules, unchanged:

1. Work only in the two main checkouts. No mirror repositories, side
   workspaces, worktrees, clones or throwaway branches.
2. No git writes in either main repository (above). A library with its own
   `.git` is committed only locally, on `fix/native-check`, through your own
   index file, never pushed, with its patch file byte-identical to
   `git diff <pin> fix/native-check`.
3. Never rebuild over `makoto/target/release/{kamotsu,makotoc}`, and never
   run cargo: no Rust service, Iroha or Kasumi build unless the owner says so.
4. Stop only processes you started, by the PID you captured. Never `pkill`
   or `killall`.
5. Loopback network only, keys generated locally and thrown away, no real
   credentials, nothing about the project sent to any outside service.
6. Keep `NOTES.md` current, and report exactly what you ran. The coordinator
   re-runs every check before it counts.
7. A decision that is the owner's is written down for the owner, not acted on.

## Where to work

- Work only in the main checkouts: `/Users/takemiyamakoto/soramitsudev/makoto`
  and `/Users/takemiyamakoto/soramitsudev/niue-payments`. Never create a git
  worktree, a clone, a branch of either repository or any side workspace.
- Write only inside the directories your assignment names. A new library is a
  plain directory `libraries/<name>/` (no `git init`). Leave new files untracked.
- In the two main repositories never run `git add`, `commit`, `stash`, `reset`,
  `checkout`, `clean` or `push`. Both carry other people's uncommitted and
  staged work.
- A pinned catalog library (`libraries/<name>` with its own `.git`) is repaired
  in place on a local branch `fix/native-check` created from its pinned commit.
  Commit locally on that branch only. Never push. Also write the cumulative
  diff against the pin to `libraries/patches/<name>-<first 8 hex of pin>-port.patch`.
  Do not edit `sources.toml` or `.gitignore`.
- Scratch files go under your package's `target/` or `$TMPDIR`. Remove them when
  done. The disk has about 25 GB free for everyone: no Rust builds unless your
  assignment says so, and then with `CARGO_TARGET_DIR=$HOME/.cache/niue-payments/makoto-conformance`
  and `--offline`.
- Never run `cargo build` in this repository and never touch `target/release`
  (pinned binaries that another check depends on).
- No network. Nothing about the project leaves this machine. Test keys and
  certificates are generated locally and never reused outside tests.

## Toolchain

- `K=/Users/takemiyamakoto/soramitsudev/makoto/target/head-d5d61bd/kamotsu`
  is the frozen 0.2 compiler (built from `master` d5d61bd). Do not rebuild it.
  `$K --package <dir> check`, `test --native`, `explain '<obligation id>'`,
  `proof-coverage --report f.json`, `fmt`. `--message-format json` for machines.
- Python is `/opt/homebrew/bin/python3.12` (the system `python3` is 3.9).
  `openssl` (4.1), `protoc` and `curl` exist. Python has no `cryptography`,
  `cbor2`, `h2` or `protobuf` module; do not install any.
- An open proof obligation refuses compilation. There is no bypass, and
  `assume` and `axiom` are refused. Done means `check` passes with nothing open.

## Read first

1. `kotowari/01-language.md` §8 and `kotowari/09-services.md` §1 and §8.
2. Working 0.2 code: `examples/0.2/{amount,router,kvstore,fees,echo,sorted}` and
   `std/` (`intrinsics.spec.mkt` holds every intrinsic's contract).
   A built-in that is not in that file passes the front end and is refused
   afterwards (U0007): at d5d61bd `vec_insert`, `vec_truncate`, `vec_pop`,
   `vec_swap_remove` and `vec_reverse`. Write `v = vec_new()` to empty a
   vector, copy a prefix to shorten it, and push, then `vec_remove` and push
   again, to insert.
3. `/Users/takemiyamakoto/soramitsudev/makoto-worktrees/_handoff/makoto-field-guide.md`
   §4 and §5 for package recipes, the policy on public functions, proof
   strategies and the conformance harness layout. It predates 0.2: heap values,
   `Result`, payload enums, methods, generics, closures, tasks, files, sockets,
   TLS and environment access now exist.
4. The catalog library your assignment names as the style reference.

## What the checker accepts (makoto-linear/4)

- Every `pub` function needs its contract in `src/<module>.spec.mkt` and at
  least one proved positive and one proved negative `example`. Keep helpers
  private.
- `E0655`: a call that takes a `&mut` argument must be a statement or the whole
  right-hand side of a `let` or assignment. It cannot be a `match` scrutinee.
- Callers can use scalar facts and `is_ok(result) ==> …` / `is_err(result) ==> …`.
  A `match result { … }` postcondition, or a fact about a struct's `Vec` field
  after a `&mut self` method call, often stays open at the caller with
  `unsupported record or enum expression [K0207]`. Prefer free functions over
  `&[u8]`, `&mut [u8]` and `&mut Vec<u8>` with length and index facts.
- Products of two variables, nested quantifiers and long closed evaluations do
  not prove. Known-answer vectors for hashes belong in a conformance harness.
- A generic record is specialised at one argument list per package. Generic
  methods, generic enums and generic trait impls are incomplete. Write
  monomorphic code.
- When something does not prove, restructure the code or the contract. Never
  weaken a safety property and never leave an obligation open. If a wanted
  contract had to be dropped, say so in `NOTES.md`.

## Design

- Manifest: start from `examples/0.2/router/Kamotsu.toml` (`makoto = "0.2.0"`,
  `proof_profile = "makoto-linear/4"`, the strict `[verification]` table). Add
  `[library] modules = [...]` and only the capabilities you use. A dependency
  path must be relative (`../<name>`).
- Allocation-free core over caller buffers with explicit bounds. A span is a
  `(start, end)` index pair into the input. Owned (`Vec<u8>`) conveniences are
  thin wrappers. Total functions unless your assignment says otherwise. Every
  failure is a value.
- Parsers are strict and bounded (depth, size, count), and reject instead of
  repairing. Compare secrets in constant time and document where that is not
  provided.
- State the useful functional property where it proves: round trips, output
  bounds, unchanged on error. At minimum memory safety, arithmetic safety and
  termination.
- `#[test]` functions and examples must pass `$K test --native`. Compare with an
  independent reference on a corpus that includes malformed input. Put the
  harness in `<package>/conformance/`.

## Found by the first lanes (2026-12-18)

- **Check every 0.1 package through a 0.2 root.** `makoto-linear/3` assumes a
  slice is at most 2^26 long; `makoto-linear/4` does not. A 0.1 library that
  passes `check` on its own can leave an obligation open, or hold a vacuous
  proof, once a 0.2 package links it (the whole closure is re-proved under the
  root's profile). Typical case: `i + 2 < e` with `i < e <= s.len()` overflows
  in the linear/4 model; write `e - i > 2`. A lane that repairs or adds a 0.1
  library keeps a small 0.2 root that links it, calls its public functions, and
  runs `check` on that root. The calls matter: a root that lists the dependency
  but never calls into it replays the dependency's own linear/3 goals and
  passes, so it shows nothing (measured with `niue_selectors`: an idle root
  passes, a root that calls `roles_for_actor` leaves
  `labels::ws_len#s38.overflow.1` open).
- **Module names are global in a linked program.** Packages link as flat
  modules, so a module name must be unique across every package a program
  links (`norito` already has `text`). Prefix modules in service packages
  (`svc_`, `gw_`, `core_`), and in libraries too: a new library module
  carries the library's name or its short prefix from the start, so no
  consumer ever has to follow a rename (chrono's four modules had to be
  renamed on 2026-12-19 after six packages linked them).
  The collision of 2026-12-19 (`frame` in both `norito` and `h2`) ended on
  12-20, when h2's module became `h2_frame`: a program may link the Kasumi
  client and the Iroha libraries together.
  Check before you add a module:
  `python3.12 -I niue-payments/niue-makoto/services/module-names.py NAME ...`
  reads every manifest's `[library] modules`, lists each name two packages
  declare, says whether your names are free, and exits 1 on a collision
  (367 manifests, 635 names, this one collision at 15:00).
- **Tests are proof obligations.** A `#[test]` assertion must be proved, so
  exact byte vectors usually cannot go there. Put known answers in examples
  over caller buffers (the checker evaluates them) or in the conformance
  driver.
- **Clock and randomness in tests.** `test --native` needs
  `--world <file>` for examples that read `time` or `rand`.
- **Shapes that stay open**, with the workaround that proved: `(w >> 64) as u64`
  on a u128 sum (use `as%`); `ensures result == (forall …)` (return the first
  mismatch index, or prove a witness in the false branch); facts about local
  array elements across loop iterations (keep them in scalars); the length of a
  `Vec<struct>` after an element update (parallel vectors, updates in
  `&mut Vec` helpers); facts established before a `break` (helper with an
  early `return`); a branch budget exhausted after unfolding a large spec
  predicate (small helpers with linear contracts).
- **Other compiler facts.** `for i in 0..64` types `i` as i32 (bind the bound
  to a `usize` first). A `const` cannot be borrowed (copy to a local). A
  `with_lock` body cannot capture `&mut`. Release builds refuse `partial fn`
  without `--unreviewed`. A background command is killed after 10 minutes on
  this machine: run long checks detached and read the log.
- **Slow checks are mostly lock waits, not proof search.** Every `kamotsu`
  run on the machine shares one witness store (`~/.cache/kamotsu/witnesses/v2`)
  behind a lock, with a 256 MiB budget that evicts other lanes' witnesses; one
  lane measured 2.5 minutes of CPU taking 25 minutes of wall time. Give your
  runs a store of their own: `export XDG_CACHE_HOME=<your package>/target/xdg-cache`
  before calling `$K` (the first run is cold and searches every obligation of
  the closure, which is CPU work that runs in parallel with other lanes).
- **Stop processes only by the PID you captured.** Never `pkill`, `killall`
  or `kill $(pgrep …)` by pattern: on macOS `pkill -f "<pattern>" -P $$`
  treats `-P $$` as more patterns and kills every matching process of the
  user, which on 2026-12-18 killed eight other lanes' checks. Start long
  commands with `cmd & pid=$!` (or record the PID a detached run prints) and
  stop that PID only.
- **Depending on another lane's library.** Its branch can be mid-edit and fail
  to parse for a few minutes. Retry before concluding it is broken, and never
  copy its sources into your package.

## Found on 2026-12-19

- **JSON errors must be serde's, in serde's order.** Where a Rust service
  puts serde_json's message into its answer (the vault's `400 INVALID_JSON`
  does), the port must produce the same text, ending in the same
  "at line L column C". Two traps, found by the `kyc_vault` lane:
  (1) `json_scan` reported an error inside a `\u` escape at the backslash,
  where serde_json reports where its reader stopped; a `serde_json` lane is
  fixing positions for every error class and adding the message texts.
  (2) serde_json streams, so it reports whichever error it meets first: a
  type error when it visits a value, or a syntax error where reading stops.
  A decoder that checks the whole body's syntax first and types second
  answers differently when a body has both. Read "Error positions" at the
  top of `serde_json/NOTES.md` for the rule and the API before writing or
  finishing a request decoder, and make your Python model follow serde's
  order independently, so the differential run can see a disagreement.
- **A check log is only as new as the last edit.** One inherited package had
  a passing log older than its last source change. Compare times before
  trusting a log, yours included.
- **Wipe before every return.** One inherited envelope returned early on a
  refusal without wiping the decoded key. Early returns are where wipes get
  lost; `aes_gcm` now wipes its own state (see the ready list), but buffers you
  own are yours to wipe.
- **A passing `test` does not mean your examples hold.** By the language
  specification (`kotowari/02-specification.md`, section 10.2) an `example`
  is checked against the contract, not the code: `==` is the old spelling
  of `admits`. The interpreter still runs the code, and when the observed
  outcome is not the stated one it passes the example and prints a note:
  "result differs. Stated 5, observed 7." So an example proves that the
  contract allows the stated outcome, and nothing about what the code
  returns, unless the contract decides the outcome. The lanes (and the
  coordinator) had been counting examples as tests of the code: the
  `torii_adapter` lane had a real defect behind such a note (one value
  meant both "checks passed" and "is JSON"), and on 2026-12-19 twelve
  packages had such notes. After every test run look at
  `grep -B1 differs <log>`. Each note is one of three things, and you find
  out which against the Rust: the code is wrong (fix it), the example
  states a value nobody computed, such as "out is all zero" for a digest
  (state the real value), or the contract is too weak to decide the
  outcome (strengthen it until the example is decided; if the prover
  refuses, say so in NOTES.md). What must be exact about the code goes in a
  `#[test]` with `assert`, or in the differential run. The only notes that
  may stay are examples about an outcome the environment decides
  (allocation failure, randomness, the clock): spell those `admits`, and
  list each in NOTES.md, so a reader can tell that every remaining note is
  one of them. Notes from a dependency (`amount::@example16`,
  `p256::@example21`, three in `tonic` at the time of writing) belong to
  that dependency's owner; name them in your report instead of fixing
  them.
- **`mk_s128`: a native build can fail on type numbering.** The frozen
  compiler names the C type of the struct with Core type id N `mk_sN`, and
  its 128-bit prelude declares `typedef __int128 mk_s128;`. A linked program
  in which Core type 128 is a struct is refused by clang (error C0712,
  `mk_s128`), in `test --native` and `build` alike; `check` is unaffected.
  It depends only on how many types the program and its dependencies
  declare, so it appears and disappears when a dependency changes. Found
  by `fi_bank`. A fix exists (two lines in `crates/makoto-cgen/src/int128.rs`,
  uncommitted; a fix-only binary in `makoto/target/services-build/bin-s128/`,
  re-run by the coordinator 2026-12-19 11:51) but adopting it is the
  owner's decision. **Keep `check` and every package that is counted as
  "builds natively" on the frozen compiler.** Until the fix is adopted:
  1. A module of fieldless enums listed first in `modules` shifts the
     numbering (see `services/fi_bank/src/fib_layout.*`). Use 129 enums,
     not a count tuned to today's closure: `fi_cases` found that with 129
     the type 128 is one of the padding enums in its test program and in
     its conformance client alike, so the count survives a dependency that
     grows (serde_json grew at 11:56 on 2026-12-19 and moved everyone's
     numbering). Say in NOTES.md that the module goes once the fix is
     adopted. It has hit `fi_bank`, `fi_auth`, `fi_cases` and the
     `iroha_json` driver so far; expect it.
  1b. When type 128 is a dependency's struct, a module of yours comes too
     late in the numbering, but a padding *package* does not: a package
     of 129 fieldless enums, named `aa_<lane>_pad`, in `layout/`, listed
     as the **first** entry of `[dependencies]` of the package the
     program's closure starts from, has its types numbered before every
     other dependency's. `fi_cases` (`aa_fcs_pad`, since serde_urlencoded
     joined its closure) and `kyc_vault` (`aa_kv_pad`, 2026-12-19 14:0x,
     after chrono grew: its server and service test programs build
     natively on the frozen compiler again, 2238 and 2237 agreeing) both
     use it; in kyc_vault a padding module had only moved type 128 onto
     another struct. Both named the package `aa_...` and listed it first;
     which of the two decides the numbering has not been separated, so do
     both. It does not always work: for the `iroha_json` `text_forms`
     driver (type 128 a struct `{u8,u64,u64,u64}`) a first-dependency
     package of 129 enums still gave C0712 (lane D, 2026-12-19), so check
     with `makotoc emit-core --pretty` what sits at type 128 afterwards
     and go to case 2 if it is still a struct. **Try this before case 2**: lanes that went to the fix-only
     compiler because "the struct is a dependency's" (fi_auth,
     fi_registration, operator_gateway's service, the Torii and iroha_json
     drivers) should try the padding package and return to the frozen
     compiler where it works.
  2. Only when neither padding helps (say in NOTES.md that both were
     tried and what type 128 became each time: any program that links `iroha`
     with the server and client libraries is past 128 struct types before
     its own first type): build that one program with the fix-only
     compiler `makoto/target/services-build/bin-s128/kamotsu` (the frozen
     compiler plus the two-line fix, nothing else), keep its `check` on
     the frozen compiler, and name the binary next to every result it
     produced, in NOTES.md, in your report and, for a service binary, in
     its README row ("native build needs the mk_s128 fix"). Use it for
     test programs and conformance drivers without asking: that beats an
     hour-long interpreter run that leaves cases unverified at the step
     limit and never opens a socket. Do not use it where padding works.
     Three facts from the compiler lane's test at 12:15: the two
     compilers emit the same C and the same binary for a program that
     does not reach type 128; witness stores do not carry over between
     them (the key includes the toolchain's digest), so the first
     fix-only build searches every goal again, which takes minutes: give
     it a copy of your store; and `build --release` writes the compiler's
     digest into `Kamotsu.lock`, so never commit a lock the fix-only
     compiler wrote. `bin-s128` is read-only and will not be rebuilt
     (kamotsu sha256 e8531a31...7fc4e, makotoc 2407ca87...a084).

- **Do not import the toolchain's `std::string`, even for a spec function.**
  Found by fi_store, reproduced by the coordinator on 2026-12-19 13:03: a
  package that depends only on `prost` and `chrono`, every capability
  granted, is refused with `E0701: string::string::String::try_clone ...
  uses alloc, which the package's [capabilities] do not grant`. The
  carried `std` is selected once for the whole program; one package's
  `use std::string::utf8_span` selects `std::string`, which is then
  linked into every 0.2 package of the program, and each is charged for
  its functions. Every 0.2 package that grants no `alloc` then fails: 19
  libraries (chrono, ciborium, data_encoding, flate2, getrandom, ipaddr,
  iroha_fs, kagemusha, language_tags, p256, pem, rsa, serde_urlencoded,
  totp, tungstenite, url, uuid, webauthn, zeroize) and four services
  (fi_models, fi_admin, fi_bank, fi_registration). **Worked around
  since 13:19:56**: `prost` and `kasumi_proto`, the only two importers,
  now take `cont`, `scalar_width` and `utf8_span` from a new module
  `prost_utf8` (a textual copy of the std definitions, kept equal by
  `prost/conformance/std_utf8_drift.py`), so `kasumi_client` can be
  linked with those packages again; the coordinator's probe (prost +
  chrono) checks in full since 13:30, 4147 obligations, where it was
  refused in seconds before. Do not answer this error by granting `alloc` in a
  manifest that does not need it. If you need a UTF-8 predicate, define
  it in your library or use a library's. The compiler lane reproduced
  each case on the frozen compiler (13:20): naming one of these anywhere
  in a 0.2 program, even in a `use` line or a spec, forces every 0.2
  package of the program to grant the listed effects: `std::string`
  (alloc), `std::collections` (alloc; it imports `std::string` itself),
  `std::env` (env and alloc), `std::net` (net). `std::cmp` has no
  effects and is safe; `std::hint`, `std::task`, `std::str`, `std::sync`
  and `std::time` are used by libraries today without this problem. The
  root-cause fix (D-207: charge a carried function only to a package
  whose own code reaches it; 69 lines in three files) is built for the
  owner and goes to no lane.
- **One world file for programs that link `tokio`.** Each example starts
  from the world file's first values, so two packages whose examples
  expect different first clock readings cannot both hold under one file
  (tokio's `deadline` examples expect the steady clock to start at 100,
  `niue_svc`'s `svc_clock` examples expected 7). The file is
  `tokio/conformance/world.json` (steady clock 100, 110, ...; wall clock
  1765000000000, ...; random bytes all zero). Write every new
  world-dependent example against it. Until `niue_svc` and the packages
  with their own `conformance/world.json` are restated, the two notes
  `deadline::@example5` and `@example7` under such a file are dependency
  notes, counted like `amount::@example16`.

## Libraries and packages ready to depend on (2026-12-18)

Re-run by the coordinator with the frozen compiler (`check` with nothing open,
native tests, each library's conformance suite). Depend on them by path; read
each `NOTES.md` first. Anything not listed is still being written or has not
been re-run: use a `pending_<library>` placeholder that fails closed.

- Hashes, MACs, encodings: `sha2` (SHA-256; SHA-512 added on its branch,
  call it as `sha512::`), `hmac` (SHA-256 and `tags_equal`; `hmac_sha1` and
  `hmac_sha512` added on its branch), `base64`, `hex`, `data_encoding`
  (base32), `subtle`, `zeroize`, `getrandom`, `itoa`, `percent_encoding`,
  `memchr`, `bytes`, `byteorder`, `arrayvec`, `pem`, `uuid`.
- `pem` was re-verified on 2026-12-19 after the review fixes (1027
  obligations; conformance 451,712 records, 0 mismatches). It now depends on
  `zeroize`, accepts P-256 scalars of 24 to 32 bytes as p256 0.13 does, and
  its length refusals moved: `p256_private` refuses DER under 59 bytes (was
  67) and `p256_sec1` under 31 (was 39). Signatures are unchanged.
- `reqwest` (HTTPS client; re-verified 2026-12-19 11:50 on tokio as of
  11:29: 6989 obligations with its closure, loopback matrix 123 of 123).
  HTTP/1.1 only. One deadline per exchange, a body limit, no redirects
  unless a profile sets them, a keep-alive pool, mutual TLS. Its TLS
  upgrade is now one call to tokio's `tls_client_handle`; reqwest has no
  handshake or name check of its own. Proved: `connect` never returns a
  TLS connection made with empty roots. No longer proved, and resting on
  tokio's code order and on tests: that a TLS connection to a DNS name has
  passed the name check (tokio's contract cannot state it). A certificate
  name refusal is now `E_NAME_MISMATCH` (-85) in every case; -84, -86 and
  -87 are gone. Host names
  that are not valid DNS names (`-a.example`, a trailing dot, `xn--`
  labels) are refused before connecting, which is stricter than rustls in
  the last case. Use the named constructors in `rq_profiles` (one per Rust
  reqwest client, 11 in all); read its NOTES.md mapping table for which is
  yours. Run its tests with `--world conformance/world.json`.
- `aes_gcm` (re-verified 2026-12-19 11:08: 1159 obligations, 1553
  conformance records, OpenSSL as peer). It now wipes what it owns on every
  path (H, the tag mask, keystream blocks, the GHASH output, the expected
  tag) and compares tags without branching; after a failed open the
  caller's buffer is unchanged (proved). It cannot wipe the AES round keys
  or the GHASH key words, which live in `aes` and `polyval`: two copies of
  the key schedule stay in dead stack after a call. That is an open owner
  decision; do not claim "key material is wiped" for anything built on it.
- `jsonwebtoken` (verification with EdDSA, ES256 and RS256, signing with
  EdDSA and ES256, JWKS selection; re-verified 2026-12-19 14:23-14:37:
  10,020 obligations; 571 of 571 native, 0 `differs`; conformance PASS
  against a model of jsonwebtoken 10.4.0 (families L 41, M 992, N 784
  all matching in this run) and 1624 OpenSSL signature checks with 0
  disagreements; `ct_check.py` PASS on its driver). It replaces `pending_jwt`, `pending_jsonwebtoken*`,
  `pending_token_library*` and `pending_token`; its NOTES.md maps each to
  its call. It never allocates: the claims JSON comes back in your buffer
  and you deserialize your own claims type. `Validation` carries the
  required set separately from the expected issuer and audience, exactly
  as the crate does: **a claim that is absent, or present with the wrong
  JSON type, passes unless it is in the required set.** The Rust services
  rely on that in places (the vault; Google and Apple ID tokens in the
  backend), so pass the same required set the Rust passes and do not
  tighten it. No HS256. Know before you rely on it: no contract states
  that `Ok` means the signature verified or that the issuer, audience and
  subject matched (that rests on the code and the corpus); one `differs`
  note is open in its own module (`jwt_header::@example23`); and
  `p256/conformance/ct_check.py` passes on its conformance driver, which
  signs ES256 (coordinator's run, 2026-12-19 14:20, `--self-test --only
  sign_core,sig_half_is_zero`: RESULT PASS, SELF-TEST PASS; the failure
  before p256's 11:59 fix was the checker's name-keyed allowance, not a
  secret branch). A service that signs ES256 (the Apple client secret)
  still runs it on its own binary.
- `totp` (RFC 4226 and 6238; re-verified 2026-12-19 14:23-14:37: 1913
  obligations, 179 of 179 native, 0 `differs`, 992 conformance records
  through the jsonwebtoken driver; `hotp` now has the exact
  `hotp_value` postcondition). `totp_time::verify_backend` is the backend's
  `verify_totp`, `totp_hotp::parse_code` its `otp::parse_code`. Pure: you
  read the clock and decode the base32 secret. Use it instead of a private
  HOTP in your package. Its comparison is constant time at source level
  only; no machine-code check was run.
- `serde_urlencoded` (query strings, forms, `Accept-Language`, and three
  pieces of Rust text behaviour; re-verified 2026-12-19 12:06: 2872
  obligations, 174 of 174 native, 156,673 and 267,636 conformance records
  with 0 mismatches). No capabilities; everything works on byte spans and
  writes into your buffer. `serde_urlencoded` decodes `web::Query` and
  `web::Form` as serde_urlencoded 0.7.1 does, with serde's and actix's
  error texts byte for byte; it replaces `pending_serde_urlencoded`.
  `ue_language` has the gateway's and FI Core's language selection.
  `ue_text` has `lower` (Rust `str::to_lowercase`, with the final-sigma
  rule; replaces `pending_unicode_lowercase`), `lower_fixed` (is the text
  already lower case), `trim` (`str::trim`) and `debug_str` (Rust
  `format!("{:?}", s)`, Unicode 17 as the pinned toolchain's std has it).
  Use these instead of an ASCII-only private copy. Inputs over 131,072
  bytes (query and form) or 16 MiB (text) are refused. Not covered: form
  transport (content type, size limits, charsets), which is the server's;
  and two `AuditQuery` date messages, which wait on chrono's error kinds.
  No Rust was run: the references are transcriptions of the crate and std
  sources, checked against their own test expectations.
- `tonic` (unary gRPC client over `h2` and `tokio` TLS; re-verified
  2026-12-19 11:22: 5804 obligations; 382 tests and examples, 264 agree
  natively, 118 not run natively; 117 of 117 loopback cases against a Node
  HTTP/2 server, among them 100,000 calls and 20,000 calls across 393
  reconnects with no descriptor left open). Unary calls only. A call
  refused by a GOAWAY that crossed it is flagged `refused` (provably not
  processed). Explicit trust list, optional leaf pins. No TCP_NODELAY (the
  host runtime has no socket options yet). Run its tests with `--world
  conformance/world.json`. Three of its examples print a `differs` note
  (`tn_body::@example4`, `tn_call::@example3`, `tn_status::@example20`);
  they are its owner's to settle.
- `kasumi_client` (the typed Kasumi client; re-verified 2026-12-19 11:25:
  11,288 obligations; 821 tests and examples, 701 agree natively, 120 not
  run natively; 95 of 95 loopback cases against a Kasumi-shaped Node
  server written from the Rust client and `kasumi_proto`, among them the
  20 s mutation deadline and 100,000 mixed calls with flat memory). It
  replaces the `pending_kasumi*` placeholders: its NOTES.md has the map,
  one row per placeholder. `kc_rpc` is one call with the Rust client's
  response checks; `kc_state` is the services' retry rules (niue-core
  `KasumiState`, the vault's conditional mutate); results are a `Copy`
  `Answer` of scalars plus a span of your output buffer. You may wire it
  now, but it is NOT yet the Rust client, and a service built on it is not
  done until these close (all with its owner):
  - it returns snapshot, staged-status and collection JSON without the
    Rust client's semantic checks, and `query` does not check duplicate
    row ids, later pages' revision or the token budget: until then the
    reply is unchecked input to you;
  - `connect` accepts an empty pin list, where the Rust transport refuses:
    always pass pins;
  - `ClientProfile` loading (owner-only files) landed on 12-23:
    `kc_files::load_file`, `connect` and `fresh`, and
    `kc_profile::require_binding`, replace `pending_kasumi_load_profile` and
    `pending_kasumi_require_binding`. Only the package that starts a service
    links `kasumi_client/files`, because it needs `fs`;
  - nothing was run against a real Kasumi server.
  Run its tests with `--world ../tonic/conformance/world.json`.
- `websocket` (RFC 6455, both sides; re-verified 2026-12-19 11:43 on
  tokio as of 11:29: 8047 obligations with its closure, 1964 loopback
  driver cases and 15 Node scenarios, plain and TLS, 0 failures). `ws_conn`
  does no I/O; `ws_io` is the tokio layer (`server_handshake`,
  `client_handshake`, `read_event`, `send_frame`, `close_handshake`). A
  message size limit is required. Stricter than actix-ws and tungstenite
  in nine places listed in its NOTES.md. No permessage-deflate, no
  subprotocols. Run its tests with `--world conformance/world.json`. It
  replaces the `pending_tungstenite` placeholders (the vault's is
  misnamed: it uses actix-ws). **From an `actix_web` server do not call
  `server_handshake`** (that is for a raw accepted stream and writes its
  own 101): follow "Entering from actix_web" in its NOTES.md
  (`check_request`, `accept_key`, `conn.upgrade`, `take_buffered_into`,
  `into_stream`, `ws_conn::open`); a compiling example is mode 4 of its
  conformance server, run over TCP and TLS. Every error from `read_event`
  and `close_handshake` now has `len` 0 and `code` 0, and
  `write_request_head` leaves `out` unchanged on any refusal. Not run:
  the websocket client over TLS, concurrent connections.
- `actix_web` (the HTTP/1.1 server; re-verified 2026-12-19 11:03: 5954
  obligations; 496 examples, 319 agree natively and 177 are not run
  natively; a demo server answered 90 of 90 driver cases on loopback and
  200,000 requests with 0 errors and flat memory). Phase three starts here:
  it replaces every `pending_actix_web`. The route table is data
  (`aw_route`: `METHOD PATTERN ID` lines, with actix's 404 / 405 rules), the
  service dispatches with a `match` on the id, a `Request` is linear and is
  consumed only by `respond`, `start_stream` or `upgrade`, so every request
  is answered exactly once. Extractor errors are actix 4.15's own texts
  (`json_error`, `payload_error`, `form_error`, `json_deserialize_error`);
  the JSON gate parses nothing, so serde's text comes from your decoder.
  `open_tls` is a server without client certificates, `open_mtls` requires
  one. `Upgraded::into_stream` hands a connection to `websocket`. Read its
  NOTES.md "Differences from actix" before mounting: no request
  `Content-Encoding`, `Host` required, absolute-form targets refused,
  deadlines actix does not have. Not covered: TLS was not run through it,
  and nothing was compared with a real actix binary. Run its tests with
  `--world conformance/world.json`.
- `kagemusha` (data model and encodings; re-verified 2026-12-19: 4286
  obligations, 7484 conformance records). Everything that needs Poseidon is
  absent until its owner wires `iroha_pasta`, which is ready (next entry).
- `toml_v1` (TOML 1.0 as the crates `toml` 0.8.23 and 1.1.8 read it, with
  their error texts; for the offline tools. Coordinator's run 12-23: check
  3,418 obligations, 183 of 183 native, `compare.py` reports all 34 broken
  references, and the two real crates agree with the references on every
  document tried: 7,000 + 397 for 0.8.23, 6,131 + 397 for 1.1.8, 5,544
  values, 0 different; logs `target/services-build/coord/logs/toml-*.log`).
  `tomlv1_doc::parse_vec`, then `tomlv1_read` for typed access.
- `iroha_pasta` (Poseidon over the Pallas field, for Kagemusha; re-verified
  2026-12-19 11:38 at 780c371: 1117 obligations through its 0.2 root
  `conformance/kagemusha`, 165 of 165 native, 4698 conformance records with
  0 mismatches, 948 of them known answers from the Iroha fixtures; tables
  equal the Rust tables and a Grain generator). `pasta_hash` has the four
  uses Kagemusha needs: `fp_hash_with_domain` (strict: an item not below
  the prime is refused), `fp_hash_with_domain_reduced`,
  `fp_hash_packed_bytes` (returns a field element; apply
  `pasta_field::fp_to_repr`) and `fp_packed_item_count`. Its NOTES.md maps
  each Rust call to its Makoto call and lists the domain words. A 0.1
  library linked from a 0.2 package: the whole library is re-proved in
  your check. The contracts prove safety, representation and the refusal
  paths; that the digest is Poseidon rests on the conformance. Nothing in
  it is constant time, and it must only be given public inputs.
- Signatures: `p256` (verification and signing; re-verified 2026-12-19 11:38
  after its 11:28 change, 2458 obligations, conformance 2404 of 2404, no
  `differs` note left). Signing equals p256 0.13 for every digest, digests
  ≥ n included (review finding F1 closed). `der_to_raw` and `raw_to_der`
  now have contracts that fix the outcome for every input (`result <==>
  strict_der(..)`, the output bytes, and a proved round-trip lemma
  `der_round_trip`); the API is unchanged and the change lies between the
  DER and Signing markers of the body. If your package links p256 and was
  last checked before 11:28, check it again. On arm64
  macOS with Apple clang its machine code has no secret-dependent branch,
  address or division and leaves no secret on the stack; registers are NOT
  cleared (6 secret words remain after a call), and Linux and x86-64
  builds, instruction timing and a timing test are not checked: see
  p256/NOTES.md. Inlining changes with the call sites, so a service that
  signs runs, from `libraries/p256`, `python3.12 conformance/ct_check.py
  --root <its package> --work <its package>/target/ct --self-test --only
  sign_core,sig_half_is_zero` on itself and needs `RESULT: PASS` and
  `SELF-TEST: PASS`. No branch is allowed by function name: the r = 0
  and s = 0 tests are public only through `sig_half_is_zero`, which the
  tool requires to stay out of line and to be called only by `sign_core`
  on the stored r and s, so where clang inlines `sign_core` no longer
  matters. Re-verified by the coordinator 2026-12-19 13:34-14:20 on the
  sources of 11:59: 2460 obligations; 116 of 116 native; 2404 of 2404
  conformance records; the reviewer's four scripts (Wycheproof 420
  checks, 164 key checks, 154 DER cases, and 0 of 6 digests differing
  from p256 0.13, where 4 of 6 differed at review time); the stack
  residue check on the release build; and `ct_check.py` on seven
  shapes (the library, the checked and release conformance drivers,
  sign-only and public-key-only roots, the jsonwebtoken driver), all
  PASS. `sig_half_is_zero` has no contract yet. Packages that use p256
  and were last checked before 2026-12-19 11:59 check again.
  `rsa` (RS256 verification, up to 4096 bits).
- Text and time: `serde_json`, `url`, `ipaddr`, `language_tags`, `chrono`.
  **chrono's modules were renamed on 2026-12-19 13:21**: `civil` →
  `chrono_civil`, `time` → `chrono_time`, `parse` → `chrono_parse`,
  `text` → `chrono_text` (the old `civil` clashed with the kernel's
  `niue_calendar`, K0003). No item was renamed; change `use` lines and
  qualified paths only. The table and the new error-kind items are at
  the top of `chrono/NOTES.md`. A package that still names the old
  modules fails in the front end (`E0334 parse is not a module of this
  package`, `E0330 cannot find DateTime`); results recorded before 13:21
  for core, fi_store, kyc_compliance, kyc_vault and fi_models/wire
  describe a state that no longer builds until each lane has adapted.
  Re-verified after the rename (coordinator, 13:30-13:33, empty witness
  store): 2739 obligations; 167 of 167 native, 0 `differs`; harness
  build 2823; `compare.py` 99,407 days, 92,400 instants, 96,742 texts
  and 31,523 duration records, 0 mismatches, with 165 known answers from
  chrono 0.4.45's own tests. New in `chrono_parse`: chrono's error kinds
  (`PE_*`, `rfc3339_error`, `rfc3339_relaxed_error`, `date_error`,
  `date_relaxed_error`), `parse_date_relaxed` (`FromStr for NaiveDate`)
  and `error_text(kind, out)`, the exact `Display` text; the recipe for
  `Query deserialize error: ...` on a date field is under "For core and
  fi_store" in its NOTES.
- Passkeys: `ciborium` (strict CBOR: no tags, floats or indefinite lengths;
  duplicate keys refused) and `webauthn` (authenticator data, COSE keys,
  `gateway_policy()` / `backend_policy(..)`, signature verdict supplied by the caller).
- Protocols and runtime: `http1`, `h2`, `tokio` (tasks, deadlines, semaphore,
  channels, TCP, TLS with client certificates). Re-verified 2026-12-19 10:47
  with the protocol-review fixes:
  - `tokio` (re-verified again 2026-12-19 11:34 after its 11:29 change:
    1677 obligations, TLS matrix 46 of 46, review 39 cases with 0 FAIL
    rows, names corpus 47,540 agree): an empty trust list is refused on
    both sides, never read as "use the default store" or "no client
    certificates". A server without client certificates is made with
    `tls_server_no_client_auth`. Name checks are
    `tls_names::leaf_dns_verdict`: SAN only, no CN fallback, no partial
    wildcards. Use these instead of writing a second name check.
    `socket::tls_client_handle(handle, host, roots, cert_chain, key, alpn,
    require_alpn, deadline_ms)` is the same handshake and the same checks
    on a raw handle, for a caller that cannot hold the linear stream (a
    connection pool): it returns the same handle on success, and after any
    `Err` the handle is already closed and must not be used or closed
    again. `TcpStream::tls_client` is now a wrapper around it, so there is
    one body. Stricter than webpki in two places: a certificate with a
    malformed name after a matching one is refused (tokio's choice, on the
    owner's list), and a host name with a trailing dot fails the handshake
    with status -100. That refusal comes from OpenSSL inside the host
    runtime, not from tokio, whose own check accepts the dot as webpki
    does. If your package was last checked before 11:29:06, check it
    again.
  - `http1` (2832 obligations): chunked bodies carry a bound on wire bytes
    per decoded byte (`CHUNK_OVERHEAD_SLACK`); the CORS contracts now state
    the allow-list property, so a caller gets it from `ensures`.
  - `memchr` (420 obligations): `find` / `rfind` require
    `needle.len() <= MAX_NEEDLE` (128).
- Wire formats: `prost` (proto3 wire runtime) and `kasumi_proto` (the KasumiData
  messages, gRPC method paths, message frame, `grpc-status`, `grpc-timeout`).
- `ed25519_dalek` (sign, `verify_strict`, prime-order verify; dalek-2
  strictness, checked against OpenSSL and RFC 8032; re-verified 2026-12-19
  11:41 at 0da8a44: 1983 obligations). New: `verifying_key_valid(key:
  &[u8; 32]) -> bool` answers what Rust's `VerifyingKey::from_bytes(key)
  .is_ok()` answers in ed25519-dalek 2.2.0, laxer than RFC 8032 exactly as
  dalek is (y ≥ p is reduced, the sign bit with x = 0 is accepted, small
  order points and the identity are accepted). Use it where the Rust
  validates a key before any signature exists; it replaces
  `pending_curve25519_decompress`. Its proved contract is only
  `small_order_encoding(key) ==> result`; equality with point
  decompression is stated in the spec and rests on conformance (160,000
  random keys in two corpora, every key literal in the Rust crates, 0
  disagreements). It costs a scalar multiplication (about half a
  millisecond) for a key that decodes.
- Service packages (niue-payments/niue-makoto/services): `niue_svc`, `core`,
  `core_fees`, `operator_gateway`, `fi_models`, `kyc_vault` (rules and
  skeletons; no package serves a request yet). Re-verified 2026-12-19 and
  safe to depend on by path: `fi_registration`, `fi_cases`, `fi_admin`,
  `fi_core` (route, environment and request-type tables), `core_native`,
  `kyc_compliance`, `fi_auth`, `fi_models` (9957 obligations at 11:40; it
  now links sha2, hmac, base64, uuid, p256, ed25519_dalek and
  language_tags, so a dependant re-proves a larger closure and may meet
  `mk_s128`) and its second package `fi_models/wire` (`fi_wire`, the JSON
  forms; separate because `serde_json` needs the `alloc` capability). The table in services/README.md says what each covers
  and what in it is still a placeholder; read the row before depending.
- In a 0.2 root, name a dependency's module by its bare name (`sha512::…`);
  `sha2::sha512::…` is refused (E0224).
- The Iroha libraries (`norito`, `iroha_*`, `blake2`, `blake3`, `blst`)
  check in place since 2026-12-19 (re-run by the coordinator 11:34-11:40:
  `closure-check.sh --in-place` 185,587 obligations; `--committed` again
  at 12:29-12:38 with six drivers and two tools: 260,650 obligations,
  exit 0). A Makoto 0.2 package
  anywhere may name them by relative path and check directly, with no
  export and no overlay; `hmac`, `pbkdf2`, `sha2` and `sha3` link beside
  them. Read `libraries/iroha/INTEGRATION.md`, section "For packages that
  check through the closure", before you wire: absolute paths are refused
  (O0005); a 0.1 package cannot link them (U0009); name only the libraries
  you call. Replace your `pending_iroha_*` placeholders as the item you
  wait on appears in `libraries/iroha/NIUE-SURFACE.md` and the owning
  lane's NOTES.md ("For <your lane>"). Several lanes are still writing
  these libraries, so an in-place check can stop on a half-written module
  (K0003, or an open obligation in a module you do not call): retry, and
  if it persists check against the committed state with
  `closure-check.sh --committed` and your own `CLOSURE_DIR`,
  `CLOSURE_LOGS` and `XDG_CACHE_HOME`. `iroha_config` and `iroha_p2p` do
  not check in place yet (owner decision pending). The export mode still
  works for the 38 pinned packages but cannot carry `tokio`, which `iroha`
  links since 10:50.
- The Torii client is in `iroha` (lane C; re-run by the coordinator
  2026-12-19 12:11-12:26 at 4d698fb: closure root 36,360 obligations;
  1853 of 1853 tests through the 0.2 root with a world file; both
  conformance drivers 5715 cases agree, 0 differ, 0 not run, with 60
  network cases over loopback TLS and 225 Ed25519 signatures among
  them). `torii_client` has `status`, `submit`, `probe`, `exchange` and
  `field`; `ledger_query` has signed queries with cursors; `multisig_read`
  the native multisig reads; `query_envelope` the signed envelope. What
  each call takes and answers is in `libraries/iroha/NOTES.md`, "For
  torii_adapter". Not there yet: the Norito `ErrorEnvelope` decoder,
  FindBlocks offset and its row decoder, node status, two contract-read
  headers, and item 13's proposal decoding (those readers never answer
  the verified code 0). A program that links this client cannot be built
  natively by the frozen compiler (C0712, see `mk_s128` below, case 2):
  the driver results above come from binaries built with the fix-only
  compiler, checked by the frozen one. Never run against a real node.
- `iroha_json` (lane D; a new 0.2 library, a plain directory; re-run by
  the coordinator 2026-12-19 12:05-12:36: check 26,382 obligations in the
  committed in-place closure; conformance 243 of 243 cases on a native
  driver, which the frozen compiler builds since 12:27). The Norito JSON
  forms, over `serde_json`, of `AccountId`, `AssetDefinitionId`,
  `AssetId`, `Quantity`/`Numeric`, `NetworkId` and `ChainId`: one `read`
  of a JSON string token and one `write` each. Use it instead of a
  private literal parser. `iroha_config` (`alias_cache`,
  `client_config`) checks through its own export only (12,678
  obligations), not in place.
- `iroha_core_zk/enrollment` (lane E; package `iroha_core_zk_enrollment`,
  Makoto 0.2; re-run by the coordinator 12:34 at de6634d: 6308
  obligations, 416 of 416 native, 12,921 conformance records with 0
  mismatches, 4 of 4 wrong references caught). The issuer's exchange
  with the enrollment worker: packets, the request digest and binding,
  the reply checks (an accepted reply provably echoes the exchange's
  config, exchange id and request digest), and the originals. Eleven
  decoders in `kwe_pending` return 41 and write nothing: they wait on
  kagemusha's data-model codecs. The transport returns 40: the host
  runtime has no Unix domain sockets yet. It follows Iroha db4e1e46;
  niue-core builds against a later revision (owner decision). Stricter
  than the Rust: replies must be canonical JSON.
- Not linkable yet: `iroha_core` (203 open obligations in inherited
  modules), `iroha_genesis` (36), `ivm_abi` (21); the integration lane is
  closing them. `ivm` waits on the owner's AES decision. Lane D's
  `iroha_core::multisig_state_key` and `iroha_genesis::signed_genesis`
  are written but cannot be used until then.

## Taking over a lane that was cut off (2026-12-19)

Every lane stopped mid-step at about 23:15 on 2026-12-18. The files you
inherit are partial and nobody has reviewed them.

- Read `niue-payments/niue-makoto/services/FINISH-PROMPT.md`: "Standing
  rules", "Where things are" and your row under "Work in progress". The
  standing rules are the owner's and bind you like this file.
- Read the inherited sources before building on them. Report anything that
  does something outside the lane's purpose (a script that reaches a host
  other than loopback, installs something, deletes outside its own scratch
  directory, or touches git in a main repository).
- Re-run `check` to see where things stand before you change anything. The
  previous agent's witness store is warm at `<package>/target/xdg-cache`;
  keep using it (`export XDG_CACHE_HOME=<package>/target/xdg-cache`).
- Create `NOTES.md` now if the package has none, and update it after every
  milestone, not at the end. You can be cut off without warning, and the
  notes are all your successor gets.
- Write only inside the directories your brief names. When you need a change
  in another lane's package, write the request into your `NOTES.md` and your
  report; do not edit the other package.
- Two lanes can share one library repository (the Iroha libraries). There,
  never `git add -A` or `git commit -a`, commit small and often on
  `fix/native-check`, wait and retry when `.git/index.lock` exists, and
  regenerate the cumulative patch from `git diff <pin> fix/native-check`
  after each of your commits. **The index is shared too**: on 2026-12-19
  one lane's commit swept up files another lane had staged (iroha
  03bcfd9 carries lane C's work under lane B's message). So do not leave
  anything staged, and commit through an index of your own:
  `export GIT_INDEX_FILE=$PWD/.git/index.<your-lane>; git read-tree HEAD;
  git add -- <your paths>; git commit -m "..."; unset GIT_INDEX_FILE;
  git reset -q -- <your paths>` (the last step only brings the shared
  index up to the new HEAD for your own paths). For a whole file that is
  yours alone, `git commit --only -- <paths>` does the same in one step.
  Check `git show --stat HEAD` after every commit: if it holds a file
  that is not yours, say so in NOTES.md and tell the coordinator; do not
  rewrite history.
- **A library that others link must check at every moment.** Service
  packages and other libraries link the Iroha libraries, `serde_json`,
  `tokio`, `chrono` and the rest in place, from the working tree, so a
  half-written edit stops every consumer's check (it did at 11:51, 11:53
  and 12:30 on 2026-12-19: a struct field under way in
  `iroha_data_model/src/account_address.mkt` refused the four tools and
  everything else that links that library). So do not develop in the
  working tree of a library that has consumers: edit a copy (your lane's
  closure copy under `target/<lane>/`, which your check script already
  makes), get `check` and your tests to pass there, then copy the
  finished files into the working tree in one step and, in a repository,
  commit at once. A new module may be written in place only while it is
  not yet listed in `modules`. If you must change a public struct or
  signature that consumers use, say so under "Renames and signature
  changes" at the top of your NOTES.md with the date and the old and new
  form, and tell the coordinator before you land it.
- Service lanes: finish the phase the package is in, then go as far into
  phase two as the ready list below allows. Replace a `pending_<library>`
  placeholder only when its library is on the ready list; keep the others
  failing closed. Phase three (a running server) can start: `actix_web`
  is on the ready list since 2026-12-19 11:03.
  Without a Rust build, conformance means known answers taken from the Rust
  tests and fixtures plus a Python re-implementation of the Rust rules, and
  the notes say which was used.
- **Phase three: what the first two servers found** (`services/core` and
  `services/operator_gateway`, reported 2026-12-19 12:48-12:52; read
  their NOTES.md before you start yours and copy the shape, not the
  files).
  - One package cannot be both a library and a binary (K0003). Put
    everything after configuration loading in a library package (the
    gateway's `service/`, module `gw_service`) and keep the binary package
    to start-up plus one call, so the conformance driver can link the
    same route layer the shipped binary runs.
  - Generate the route table from the Rust registrations with a script
    and check it against them on every run (`core/conformance/routes.py`,
    `operator_gateway/conformance/check_routes.py`): paths, methods,
    extractor kind and each `JsonConfig`/`PayloadConfig` limit. Do not
    copy limits from the `actix_web` demo tables: its Core demo gives the
    Kagemusha enrollment route 262,144 bytes where niue-core uses 724,996.
  - While start-up still refuses at a placeholder, test the route layer
    with a driver binary that starts it on 127.0.0.1 with a throwaway
    configuration (`core/conformance/server/assemble.py` and
    `driver_main.mkt`; `operator_gateway/conformance/http/`), and test the
    shipped binary's start-up refusals separately. Say in the README row
    which of the two each number comes from.
  - Stop the driver through a control port, not by reading standard
    input: a task blocked on stdin holds one runtime worker, and with 4
    workers every fourth connection then timed out. The runtime has no
    signal operation yet, so a shipped binary does not stop gracefully on
    SIGTERM; record it, do not work around it.
  - Run a soak (200,000 requests) and record errors, the resident-size
    range and whether the graceful stop lost a request.
  - Rust's `json!` sorts object keys; a body the Rust builds with it must
    be written in sorted order, not struct order (found on Core's 503
    readiness body). Rust's error envelope always carries `"details":{}`.
  - Keys for the driver are throwaway keys made by the run under the
    package's `target/` and removed when it ends.
  - Adding `jsonwebtoken` or `serde_urlencoded` to a closure moved type
    128 onto a struct in both packages: expect `mk_s128` (above) the
    moment a dependency joins.

## Notes and report

Keep `<package>/NOTES.md` current as you go, so another agent can take over:
status, public API, what is proved, what is missing against the Rust crate,
conformance commands and counts, each checker or compiler limit you hit with a
minimal reproduction, and decisions for the owner.

End with one report that leads with the outcome: what is finished and what is
not, each check you ran with the exact command and its result, failures with
the output that shows them, and what you could not verify. Do not call
something done unless you ran the check that shows it.
