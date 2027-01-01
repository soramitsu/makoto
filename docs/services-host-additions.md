# Host additions for service ports (D-206) and compiler fixes

Status: uncommitted working-tree changes on base commit
`d5d61bdcc125009baf7510f6e12b32511eddcf5ae594d1ee885f599dd2a488aa`, for owner review.
Decision records: [D-206 to D-215](../kotowari/DECISIONS.md). Language text: ch. 01
[§6.4](../kotowari/01-language.md#64-built-in-operations) and
[§8.11](../kotowari/01-language.md#811-effects-intrinsics-and-capabilities).

The additions are additive. Seven host operations are appended to the end of the 0.2 host
table (`crates/makoto-core/src/host.rs`): `os_harden_process` and `os_file_stat` (D-206),
`os_tls_server_no_client_auth` (D-210), `os_tcp_nodelay` (D-213), `os_unix_connect` and
`os_path_stat` (D-214), and `os_signal_wait` (D-215), so every earlier
operation keeps its position, serialized tag and contract. `os_open` gains modes 6 and 7, which returned `-EINVAL`
before. The `os_open` contract already allowed that result, so no proved program depended on
it. `os_file_snapshot` and its 64-byte layout are unchanged.

The [Windows follow-up](native-proof-tasks.md#windows-host-operations-and-input-dependent-reads-2026-12-26)
records the later native x86-64 and cross-target checks. The original
host reports below describe what was run at their respective revisions.

## What was added

### `os_harden_process() -> i64` (effect `env`)

```
pub fn os_harden_process() -> i64
    uses env
    ensures (-4095 <= result && result <= -1) || (result == 0);
```

| Host | Behaviour | Result |
| --- | --- | --- |
| Linux | `setrlimit(RLIMIT_CORE, {0, 0})`, then `getrlimit` must read 0/0; `prctl(PR_SET_DUMPABLE, 0)`, then `prctl(PR_GET_DUMPABLE)` must read 0. This is the `niue-core/src/private_process.rs` sequence. | 0, or `-errno` of the failing call, or `-EPERM` when a read-back differs |
| macOS | nothing changes | `-ENOTSUP` (−45) |
| Windows | nothing changes | `-ENOTSUP` (−95, the Linux numbering the Windows runtime uses) |
| interpreter | refused, `K0507` "os_harden_process requires checked native execution" | — |

The effect is `env`. The operation changes only the process's own attributes, and only restricts
them, and `env` already describes the process. A new effect would need a language
change before any manifest could grant it. The caller decides whether to keep running
without protection. Both settings are process-wide and inherited by every task.
`PR_SET_DUMPABLE 0` also makes `/proc/self/*` owned by root and stops ptrace attach by
other processes of the same user. A second call returns 0 again.

### `os_file_stat(h: i64, out: &mut [u8]) -> i64` (effect `fs`)

```
pub fn os_file_stat(h: i64, out: &mut [u8]) -> i64
    uses fs
    ensures (-4095 <= result && result <= -1) || (result == 64)
    writes out[0 .. 64];
```

It accepts file, directory and lock handles. Socket and listener handles give `-EBADF`, a
forged or closed handle `-EBADF`, and `out.len() < 64` gives `-ENOBUFS`. On failure nothing
is written. On success it writes eight little-endian `u64` words and returns 64:

| Word | Bytes | Value |
| --- | --- | --- |
| 0 | 0..8 | `st_mode`: file type (`S_IFMT`) and the twelve permission bits (`07777`) |
| 1 | 8..16 | owner uid |
| 2 | 16..24 | owner gid |
| 3 | 24..32 | the process's effective uid at the call |
| 4 | 32..40 | the process's effective gid at the call |
| 5 | 40..48 | device (as in `os_file_snapshot` word 0) |
| 6 | 48..56 | inode (as in `os_file_snapshot` word 1) |
| 7 | 56..64 | link count (as in `os_file_snapshot` word 2) |

A caller can check an exact mode (`word0 & 07777 == 0o400` or `0o600`), the type
(`word0 & 0o170000`), owner equality (`word1 == word3`), and identity against a snapshot or
another handle. The window is exactly `[0, 64)`, so bytes after 64 keep their proved
values. The contract has no clause about the values (H5).
Windows returns `-ENOTSUP` because POSIX bits do not describe a security descriptor.

### `os_open` modes 6 and 7: no symlink anywhere

| Mode | Opens | Handle kind |
| --- | --- | --- |
| 6 | an existing regular file, for reading | file (`os_read`, `os_read_at`, `os_file_snapshot`, `os_file_stat`) |
| 7 | an existing directory | directory (`os_dir_next`, `os_sync`, `os_file_stat`) |

The path must be absolute and canonical: `/` or `/c1/…/ck`, with no empty, `.` or `..`
component and no trailing slash. Any other path gives `-EINVAL` before the system is
touched. With no link followed, the object opened is the one the path names.

| Case | Mode 6 | Mode 7 |
| --- | --- | --- |
| a symlink as the last component | `-ELOOP` | `-ELOOP` |
| a symlink as any earlier component | `-ELOOP` | `-ELOOP` |
| a FIFO, socket or device | `-EINVAL`, without blocking | `-ENOTDIR` |
| a directory | `-EINVAL` | handle |
| a regular file | handle | `-ENOTDIR` |
| a regular file as an earlier component | `-ENOTDIR` | `-ENOTDIR` |
| missing | `-ENOENT` | `-ENOENT` |

Implementation (`crates/makoto-cgen/src/host_io.c`):

- Linux: `openat2(AT_FDCWD, path, {flags, 0, RESOLVE_NO_SYMLINKS})`. The system call
  number is 437 on x86-64 and arm64; it is defined locally if the C library headers lack
  it. On `ENOSYS` (kernel before 5.6) or `EPERM` (seccomp filters written before openat2)
  it falls back to the walk.
- The walk (the Linux fallback, and the macOS implementation): open `/`, then
  open each earlier component relative to its parent's descriptor with
  `O_DIRECTORY | O_NOFOLLOW` and search-only access (`O_PATH` on Linux, `O_SEARCH` on
  macOS). The parent stays open until the child is open, so a component cannot be swapped
  for a link between steps. The last component is opened with the mode's flags plus
  `O_NOFOLLOW`. After a refused step, `fstatat(…, AT_SYMLINK_NOFOLLOW)` reports a link as
  `-ELOOP` whatever error the system gave (`ELOOP` or `ENOTDIR`).
- Windows uses a [handle-relative NTFS walk](../formal/native/windows/FileIO.md#opening-without-links)
  for modes 6 and 7. It accepts a drive-rooted path or a path starting at
  the current drive root. Each component is opened relative to the preceding
  directory handle. A junction or other reparse point returns `-ELOOP`.

macOS also has `O_NOFOLLOW_ANY`. The runtime does not use it, so the walk that serves as the
Linux fallback runs on the development host. The contract tests use it as an independent check:
every mode 6 and mode 7 result there must agree with it on whether the open succeeds.

## Compiler fixes

1. **`E0907` for a `loop` with no `break`** (reported as `E0890` "the front end produced
   ill-formed Core"). Minimal reproduction with the frozen compiler:
   `partial fn main() -> u8 uses io { loop { print_str("x"); } }`. The same error occurs for
   a `loop` left only by `return`, a unit `main`, a helper function, `continue`, and a loop
   inside one branch of an `if` whose other branch returns. Cause: the front end lowers
   `loop` to a Core `While` with condition `true`. It marks the code after a `loop` without
   `break` as unreachable, but emits nothing. Core keeps the false edge of every `While`, so the
   validator sees a path from that edge to the end of the body with neither `Return` nor
   `Unreachable` (`crates/makoto-validate`, the `exits` rule). Fix
   (`crates/makoto-front/src/control.rs`): after the `While` of a `loop` without `break`,
   emit `Unreachable`, as the front end already does for the `unreachable` expression.
   Ukehi raises its `unreachable` goal under the false edge's fact `true = false`, and
   it discharges at once. No program accepted before has such a loop, because every one was
   refused with E0907. Obligation totals of existing packages therefore do not change.
   Regression tests: `tests_02::loop_without_break_ends_the_path` (front end and
   validator, eight shapes, plus the `break` and `E0735` controls) and
   `kamotsu/tests/host.rs::a_loop_without_break_checks_with_its_exit_closed` (check),
   `::a_loop_left_only_by_return_builds_and_runs` (native, exit status 3). The websocket
   lane reported the same fault from another side (`libraries/websocket/NOTES.md`, "Checker
   and compiler limits hit"): a `loop` whose only exits are `return`s, as the last statement
   of a non-`main` function, with a `u64` result and with a unit result and `return;`. Both
   programs, verbatim with a `main` that calls them (`target/services-build/repro/wsloop`,
   `wsunit`), fail on the frozen compiler with `E0890 … (E0907)` at `check` and `build`. With
   this lane's compiler both check, build and run (exit statuses 4 and 5, as written). It is
   the same cause and the same fix. The front-end test now has eight shapes: the unit helper
   left only by `return;` was added for this report.
2. **`C0101` "vec_extend_from_slice takes a shared slice"** at `build`, after the front end
   and the proofs had accepted the program. Minimal reproduction with the frozen compiler:
   `const H2: [u8; 3] = [2u8, 104, 50];` then `vec_extend_from_slice(&mut v, &H2)`. Cause: a
   shared loan of a package constant lowers to `Arg::Const`, and the code generator
   (`crates/makoto-cgen/src/emit_02.rs`) accepted only `Arg::Shared` there. Fix: read the
   constant's array in read-only data (`constant_slice`, for any element type; an empty
   array needs no object). Regression tests: `emission_tests::core02::vectors_extend_from_constant_loans`
   (bytes, an empty array and `u64` elements, checked and release) and
   `kamotsu/tests/host.rs::a_constant_extends_a_vector_natively`. As first written, that
   native test (ignored by default, and never run) did not prove: three extensions after
   one reservation leave the second precondition open (`K0207`, the length of the vector
   after a `&mut` call). It now reserves before each extension, and passes. A reviewer
   should look at `constant_slice`: the source pointer is `mk_constN.data` of the constant
   in read-only data, the count its declared length, and the copy is the same guarded
   loop that serves `Arg::Shared`.
3. **`test --native --sanitize` stopped before ThreadSanitizer** when a case had no native
   harness (`K0102` "asan requires a nonempty suite with a native harness for every case").
   Ch. 05 §11.3 makes a skipped case fail sanitizer qualification, and that rule is kept.
   The change is local to `crates/kamotsu/src/native/harness.rs` and
   `crates/kamotsu/src/commands/test.rs`. Both instrumented builds now run every case that
   has a harness, and the `K0102` refusal comes after the ThreadSanitizer pass, with the
   same exit status as before. Letting a suite with skipped cases *pass* would change
   §11.3 and is left to the owner. Regression test:
   `kamotsu/tests/host.rs::sanitizers_run_every_harnessed_case_before_refusing_a_skipped_one`
   (one `#[test]` and two examples with a harness, two examples that manufacture a linear
   value: each harnessed case passes under both `asan` and `tsan`, then `K0102`). As first
   written, that test (ignored by default, and never run) placed examples of functions
   without contracts in the spec file (`E0335`) and looked for a word the `K0506` message
   does not contain; it was rewritten and passes. With the frozen compiler the same package
   runs `asan` only, then stops with `K0102`.

4. **`E0701` for `std` functions that a package never calls** (from the Kasumi client lane).
   Kamotsu selects one set of `std` modules for the whole 0.2 graph
   (`crates/kamotsu/src/package/local.rs`, `carried_sources`). It links that set into every
   package's check (`link`, `link_std`). Komainu (`crates/makoto-front/src/lib.rs`,
   `check_capabilities` over `EffectFacts::per_fn`, built in `finish`) charged every linked
   function to the package. So a library that imports nothing from `std` failed once a
   sibling imported `std::string`. Minimal reproduction with the frozen compiler: an app
   depending on `quiet` (no `[capabilities]`, no `std` use) and on `texty` (`alloc`, uses
   `std::string::String::new`). `check` on the app fails with three `E0701` errors for
   `String::try_clone`, `try_from` and `try_push_str`. This is a local change (D-207). The
   front end gains `check_linked_package_with_carried_std`. A function of a carried `std`
   module enters `per_fn` and `used` only when a function outside those modules reaches it
   by calls. Kamotsu passes the graph's `std` modules, or an empty set when it checks `std`
   itself. Nothing is weakened: a caller must declare its callees' effects, so a reached
   allocating `std` function still makes its caller need `alloc`. Every linked function is
   still elaborated, validated and proved. Ordinary dependencies are still charged in full
   (ch. 01 §5.2). The visible effect beyond the fixed refusals: a certificate's
   `capabilities.used` no longer lists effects of `std` functions the package does not
   reach, and the `functions` list of `kamotsu audit` (`crates/kamotsu/src/commands/audit.rs`,
   also built from `per_fn`) no longer lists those functions. `reachable ⊆ used` still holds, because the entry point is never a `std`
   function. Why the reachability is safe to rely on: Kamotsu refuses a package module
   whose name is a carried `std` module (`link`, "conflicts with the toolchain library
   module"), so `is_carried` cannot exempt a package's own function; the walk starts from
   every non-carried function of the package (tests and functions that only examples call
   included), so a `std` function that any of them calls, directly or through other `std`
   functions, is charged. With this change, the `alloc` grant that the Kasumi lane added to
   `libraries/h2/Kamotsu.toml` can come out. Checked on copies outside the repository: h2
   without the grant, with `kasumi_proto` and `prost` unchanged, under a root (`io`,
   `alloc`) that calls `flow::credit` and `kasumi_proto::bytes_request_len`. The frozen
   compiler refuses the graph with the three `String` `E0701` errors; this lane's compiler
   checks it (4839 obligations replayed, 236 functions, 335 examples). The file itself was
   left alone (another lane's).
   Regression tests: `tests_02::only_reached_functions_of_the_carried_std_are_charged` (front
   end: unreached, reached through a second `std` function, the old behaviour with an empty
   set, and an ordinary dependency) and
   `kamotsu/tests/host.rs::a_package_is_charged_only_for_the_std_functions_it_reaches` (the
   three-package graph, plus the control where `quiet` reaches `String::try_from` and is
   refused for its own function).
   The same fault later stopped fi_models (its W4) and the fi_store lane. The probe is a
   root granting every capability that depends only on `prost` and `chrono`. Under the
   frozen compiler it is refused with the three `String` errors in about 5 s. With the fix
   it checks: 167 functions, `check passed`. chrono grants nothing, and prost's
   `use std::string` selects the module for the whole graph. Which carried modules have
   the effect (std at d5d61bd; every `uses` clause in `std/`):
   - `std::string`: `alloc` (`String::try_clone`, `try_from`, `try_push_str`).
   - `std::collections`: `alloc` (`append_entry`, `append_selected`,
     `HashMap::try_insert` and `try_get_clone`), and through its own `use std::string`
     the three above.
   - `std::env`: `env` and `alloc` (`snapshot`).
   - `std::net`: `net` (`connect`, `TcpStream::recv` and `close`).
   - `std::cmp` declares no effect, and no module uses `io`, `fs`, `time`, `rand` or
     `thread`.

   Under the frozen compiler, any 0.2 package naming one of these modules anywhere in a
   graph, even in a specification or a `use` line, forces every 0.2 package of the graph
   to grant those effects. A second test file, `crates/kamotsu/tests/carried_std.rs`
   (now [`carried-std.sh`](../toolchain/package-tests/carried-std.sh)),
   holds the W4 shape and the probe shape for each of the four modules. Before the fix
   every case fails with exactly the errors listed above, and with it every case passes.
   A build with this fix alone is in `target/services-build/bin-d207` (d5d61bd plus the
   three source files and the test; read-only; for the owner, not for lanes). Diff:
   `crates/kamotsu/src/package.rs` +6/−2, `crates/kamotsu/src/package/local.rs` +6/−2,
   `crates/makoto-front/src/lib.rs` +57/−7, in total 69 insertions and 11 deletions in
   three files. The tests are separate (`tests_02.rs` +108; `carried_std.rs`, a new file).
   The other repair the coordinator named, selecting carried modules per package, was
   not made. It would change which `std` modules each package links, and with them the
   Core of packages that import none. Charging only what is reached keeps the linked
   program as it is, by construction: only the charged facts change (`capabilities.used`,
   the audit's function list).
5. **128-bit example values in the native harness** (from the `core_fees` lane). The
   native runner of `kamotsu test --native` builds one Core harness per case
   (`crates/kamotsu/src/native/harness.rs`). Two faults, both reproduced with the frozen
   compiler on a package with `add_amount(a: u128, b: u128) -> (bool, u128)` and
   `half(a: u128) -> u128`:
   - An argument of 2^127 or more (`u128::MAX` in `core_fees`' `add_amount(u128::MAX, 1)`)
     is held by the interpreter as `Value::Big`, which `Gen::value` did not accept: the
     case was skipped with `K0506` "a value of an unsupported shape for type u128".
   - A 128-bit result outside `u64` (`i64`) was printed through a checked cast to the
     64-bit `print_uint` (`print_int`). The native run faulted (status 102,
     `main::harness_N#…overflow`), and the case was reported as a disagreement
     (`K0505`), so `test --native` failed on a correct program:
     `half(36893488147419103232) == 18446744073709551616`.

   Fix: an argument `Value::Big` becomes the exact literal (`ConstVal::Int` carries the
   decimal text; the code generator already emits any `u128` literal). A 128-bit result
   is printed by straight-line Core (`print_wide`, `print_u128`): the magnitude is split
   into three base-10^19 digits that each fit a `u64`, the leading digit is printed
   without padding and each later digit is padded to 19 places; a negative `i128` prints
   `-` and then `-(x + 1) + 1` computed in `u128`, so `i128::MIN` cannot overflow. Every
   operation is in range, so the checked build cannot fault there. The printed text is
   what `render` prints for the interpreter's value, so the comparison is unchanged for
   every other type. This is test infrastructure only: no proof, no language rule and no
   generated program code changes. Regression tests:
   `native::harness::tests::wide_integers_are_passed_and_observed_exactly` (unit test:
   ten `u128` values that reach every branch of the printer, seven `i128` values including
   both limits, and the `(bool, u128)` result; each harness is emitted, then run in the
   interpreter, and its output must equal `render` of the example's result) and
   `kamotsu/tests/host.rs::wide_integer_examples_run_natively_and_agree` (native: eleven
   examples, all run natively, none skipped, none disagreeing).
6. **`C0712` "typedef redefinition" when Core type 128 is a struct** (from the fi_bank
   lane). `layout.rs` names the C type of the struct with Core type id N `mk_s{N}`, and the
   128-bit prelude (`int128.rs`) also declared `typedef __int128 mk_s128;`, which nothing
   used (`i128` values go through the `mk_u128` carrier). A program whose type 128 is a
   struct, which depends on everything it links, stopped in clang. Fix
   (`crates/makoto-cgen/src/int128.rs` only): the prelude declares only `mk_u128`, and its
   static assertion names `__int128`. No other fixed C identifier can be produced by a
   generated family. 253 fixed `mk_` names reach a unit or its link, from the preludes, the
   embedded `.h` and `.c` files, the host runtime and the Windows recipe files. The 29
   families are numbered ones such as `mk_s{N}` and `mk_bulk_map{N}_{i}`,
   `mk_bulk_{kind}{bits}`, type-named ones such as `mk_vec_{ctype}`, and closed sets such as
   `mk_{op}`. Only `mk_s128` was reachable before the fix, and none is after it.
   `crates/makoto-cgen/tests/fixed_names.sh` checks this by scanning `src/`. It fails as
   well on a name template that belongs to no listed family, and it carries a negative
   control. Reproduction: `repro/s128` (140
   structs and a `u128`): the frozen compiler stops with `C0712`, the fixed one builds, and
   the program prints 420. fi_bank's conformance client without its padding module
   `fib_layout` stops with `C0712` on the frozen compiler and agrees in all 751 372 calls with
   the fix. On p256's conformance package, actix_web's demo, fi_cases and fi_bank the Core
   digests, obligation counts and test logs are the same with and without the fix, and the
   emitted C differs only in the two prelude lines. Regression tests:
   `int128::tests::prelude_names_stay_outside_the_generated_families` and
   `crates/makoto-cgen/tests/type_names.rs`, now the program `type_names` of
   [the C checks](../toolchain/cgen/check.sh) (type 128 a struct next to `u128` arithmetic;
   checked and release units compile and run, plain and sanitized; no typedef twice in a
   program, a library unit or its header). A fix-only build is in
   `target/services-build/bin-s128` (head-d5d61bd plus this file and its test, nothing else;
   frozen, kamotsu `e8531a31…`, makotoc `2407ca87…`). Mixing it with the frozen compiler is
   safe but not free. On three packages that never reach type 128 (base64's conformance
   client, serde_json's conformance, tokio's echo conformance) both compilers give the same
   Core digests, obligation counts and verdicts, and byte-identical executables. The C is
   byte-identical except the two prelude lines in a program with a 128-bit integer.
   A witness store warmed by one compiler saves nothing for the other: the store key
   includes the toolchain's build digest (`kamotsu/src/witness_cache/content.rs`), so the
   other compiler searches every goal again and finds the same witnesses. `Kamotsu.lock`
   records which compiler wrote it, in its `build` lines.
7. **`C0713` "native artifact imports disallowed symbol `_fstatat`" at `build --release`**
   (found by this lane at 13:0x, a fault of its own D-206 and D-214). A release build on
   macOS checks the linked program's libSystem imports against `IMPORTS` and
   `RUNTIME_IMPORTS` in `crates/makoto-cgen/src/recipe.rs`. A debug build does not, and the
   lane's native tests built debug only. The runtime functions added for the services
   import nine symbols outside the list: `openat`, `fstatat`, `getegid` and `strchr` (open
   modes 6 and 7, `os_file_stat`: D-206), `strrchr` (`os_path_stat`, `os_unix_connect`:
   D-214), and `pipe`, `pthread_once`, `pthread_sigmask` and `sigaction`
   (`os_signal_wait`: D-215). So every release build since services-0.2 (10:32) of a
   program that opens a file with mode 6 or 7, or calls `os_file_stat`, `os_path_stat` or
   `os_unix_connect`, was refused. Measured by compiling the three default runtime units
   (`host_io.c`, `host_net.c`, `rt_sched.c`) and listing their undefined symbols
   (scratchpad `imports/imports.py`): at d5d61bd 97 symbols, all in the lists; in this
   lane's tree 107, nine outside the lists; with the nine added, none. Reproduction:
   `kamotsu build --release --unreviewed` of `examples/0.2/host_additions` with bin-r10
   stops with `C0713` for `_fstatat`. Fix: the nine names join `RUNTIME_IMPORTS`. The list
   is part of the recipe record, so the recipe identity of release builds changes with
   it, as it does with any runtime change. Regression tests: the native tests
   `services_host_additions_run_natively_on_real_files` and
   `stop_signals_reach_a_waiting_program_by_pid` now also build `--release`, and the
   second runs the release binary. The Linux recipes link statically and have no import
   list; the Windows list (`recipe/windows/services.rs`, `allowed_external`) names host
   operations only and already had every addition.

## Security fix: an empty TLS trust list is refused (D-208)

Requested by the tokio lane (`libraries/tokio/NOTES.md`, review finding F1). Before this
change `mk_os_tls_client` (`crates/makoto-cgen/src/host_net.c`) called
`SSL_CTX_set_default_verify_paths` when `ca_len == 0`, so an empty trust list meant
OpenSSL's default store: the file `SSL_CERT_FILE` names and the directories `SSL_CERT_DIR`
names, else the locations compiled into `libcrypto`. A service whose roots file was missing or
empty then trusted whatever the environment pointed at, and nothing reported it. The
Windows runtime (`recipe/windows/tls.c`, `default_roots`) did the same.

Change:

- `host_net.c`: `ca_len == 0` joins the argument checks of `mk_os_tls_client` and gives
  `-EINVAL` before any TLS state exists; the socket is closed, as for every refused
  argument (`upgrade_failed`). The roots are then always `load_roots`, which already
  required at least one certificate. The comment on the trust store now says which
  operation reads the default store.
- `recipe/windows/net.h`, `ws_upgrade`: the same refusal (`-22`) for `MK_TLS_CLIENT`, so
  `tls.c` never reaches `default_roots` for that mode.
- Ch. 01: the `os_tls_client` row and the Windows paragraph of §6.4.
  `docs/windows-services.md`: the trust-store paragraph.
- `os_tls_verified` and `os_tls_server` were left as they were in this step, then changed
  when the review-fix lane asked for both: see D-210 and D-211 below.

Proofs: the contract of `os_tls_client` already allows every result in `[-4095, -1]`, so no
obligation changes and nothing proved depended on success with an empty list. Callers:
`libraries/tokio/src/socket.mkt` and `libraries/reqwest/src/rq_client.mkt` already refuse
empty roots before the call, and no other Makoto source in `makoto/libraries` or
`niue-payments` calls `os_tls_client`.

Regression tests:

- `crates/makoto-cgen/tests/host_contracts/contracts.c` (run by
  `crates/makoto-cgen/tests/runtime/run.sh`, plain, ASan with UBSan, and TSan builds):
  with `SSL_CERT_FILE` naming the file that holds the test root, a client with an empty
  `ca_pem` gets `-EINVAL` and its handle is closed (`-EBADF` after); the same for a client
  that presents a certificate chain. Before the change the first case was expected to
  succeed. Locally generated test authorities, loopback only.
- `scripts/windows-crypto/check-tls.py`: the client cases that relied on the default store
  for an `M` (`os_tls_client`) upgrade now pass the root explicitly, and a new case expects
  `-22` for an empty list. Not run here (it needs the Windows toolchain and a Windows host).

## Security fix: TLS names come only from subjectAltName (D-209)

Also requested by the tokio lane (`libraries/tokio/NOTES.md`, review finding F2, low).
`client_bind` (`host_net.c`), which serves `os_tls_verified` and `os_tls_client`, called
`SSL_set1_host` with OpenSSL's default host flags: with no DNS subjectAltName in the leaf,
OpenSSL compares the subject CN, and it accepts partial wildcards (`f*.example.test`). Both
are refused by RFC 9525 §6.3 and by rustls-webpki, which the Rust services use.

Change: before `SSL_set1_host`, `SSL_set_hostflags(ssl, X509_CHECK_FLAG_NEVER_CHECK_SUBJECT |
X509_CHECK_FLAG_NO_PARTIAL_WILDCARDS)`, in `host_net.c` and in the Windows provider's
`recipe/windows/tls.c` (which now includes `openssl/x509v3.h`). Ch. 01 states the rule in
the `os_tls_verified` and `os_tls_client` rows. The tokio and reqwest name checks can stay
as defence in depth. The change only refuses peers, within every contract, so no proof
changes. It also changes `os_tls_verified` for programs of the 0.1 profile built with
this toolchain (the recorded 0.1.0 toolchain is untouched). `tls.c` is an input of the
Windows crypto provider, so the provider must be provisioned again (it already had to be,
for `rt_abi.h`).

Regression tests, in `contracts.c`: three servers on loopback with leaves issued by the
test intermediate. A leaf with subject CN `cn.example.test` and no subjectAltName is
refused for that name (`-EPROTO`, socket closed); a leaf with `DNS:f*.example.test` is
refused for `foo.example.test`; a leaf with `DNS:*.example.test` is accepted for
`foo.example.test` and echoes. The same three cases run through `os_tls_verified`.
Negative control: the same suite against a copy of the runtime without the two flags fails
at the first case (`tls_open(&cn_srv, "cn.example.test", …) is 0, expected -EPROTO`), so
the test detects the old behaviour.

## Security fix: a TLS server needs a CA or says it authenticates no client (D-210)

Requested by the review-fix lane (`libraries/tokio/NOTES.md`, protocol review F1, server
side). `mk_os_tls_server` read an empty `ca_pem` as "request no client certificate", so an
empty or missing CA file turned mutual TLS off and the handshake succeeded.

Change:

- `host_net.c`: both server upgrades share `tls_server_upgrade(…, bool client_auth)`.
  `mk_os_tls_server` passes `client_auth = true`, and `ca_len == 0` is then an argument
  error: `-EINVAL` before any TLS state, socket closed (`upgrade_failed`).
- New operation `os_tls_server_no_client_auth(h, cert_pem, key_pem, alpn, deadline_ms) -> i64`,
  effect `net`, appended at the end of the 0.2 host table after D-206's two
  (`crates/makoto-core/src/host.rs`, `std/intrinsics.spec.mkt`, `rt_abi.h`), so no position,
  tag or contract moves. Its contract is the status range of `os_tls_server`
  (`-4095 <= result <= -1 || result == 0`). C entry `mk_os_tls_server_no_client_auth`, which
  passes `client_auth = false` and never requests a client certificate. It needs the TLS
  libraries like the other TLS operations (`host_libraries.rs`).
- Windows: `recipe/windows/net.h` refuses an empty `ca_pem` for `os_tls_server` (`-22`, socket
  closed) and implements the new entry through `ws_upgrade` with a `no_client_auth` flag;
  `recipe/windows/provider.rs` allows the new external symbol. Not compiled here.
- `scripts/windows-crypto/tls/src/main.mkt`: without `MAKOTO_TLS_CA` its server now calls the
  new operation instead of `os_tls_server` with an empty CA. Not run here.
- Ch. 01 §8.11: the `os_tls_server` row and a row for the new operation.

**Callers that must move (request to the tokio lane).** Tokio's
`TcpStream::tls_server_no_client_auth` (`libraries/tokio/src/socket.mkt`) calls
`os_tls_server` with `&none[0..0]`. Built with this toolchain it now gets `-EINVAL` and the
socket closed, so it must call `os_tls_server_no_client_auth(handle, &cert_chain, &key,
&alpn, deadline_ms)` instead. The frozen compiler (`target/head-d5d61bd`) does not know the
new operation, so the tokio change has to land together with this toolchain. A search of the `.mkt`
sources of `makoto` (libraries included) and `niue-payments` for `os_tls_server` found no
other caller besides the Windows script and the services gate fixture
(`crates/kamotsu/tests/fixtures/services_gate/host_contracts.mkt`, which only checks the
status range).

Proofs: the `os_tls_server` contract already allowed `-EINVAL`, so nothing proved depended on
success with an empty CA; tokio's own spec already says `tls_server` refuses empty
`client_roots`.

Regression tests:

- `contracts.c`, `server_round`: a raw OpenSSL client thread against `mk_os_tls_server` and
  `mk_os_tls_server_no_client_auth` on loopback. With the root as CA: a client with a
  certificate from the CA is served (echo); a client without a certificate gets `-EPROTO`;
  a server whose CA is an unrelated root gets `-EPROTO`. With an empty CA, with and without a
  client certificate: `-EINVAL`, socket already closed (`-EBADF`). The no-client-auth
  operation serves a client without a certificate and one with a certificate. In each case
  the client completes its round exactly when the server's upgrade succeeded.
- [`host-promises.sh`](../toolchain/package-tests/host-promises.sh) (first the test
  `the_tls_server_without_client_auth_is_a_net_operation_that_promises_no_success`): the
  status-range claim checks; claiming success is refused (`K0201`); the call needs `net`
  (`E0700` under `fs` only); a 0.1 package does not see the operation.
- `makoto-core` host table test (47 operations, 16 of 0.2, the new one last with effect
  `net` and five parameters) and the `host_libraries` test (needs TLS).

## Security fix: `os_tls_verified` uses a fixed trust source (D-211)

Requested by the review-fix lane (`libraries/tokio/NOTES.md`): "`os_tls_verified` also uses
the default store: same treatment". `tls_upgrade` called `SSL_CTX_set_default_verify_paths`,
so `SSL_CERT_FILE` and `SSL_CERT_DIR` chose what a verified upgrade trusts (D-160). Whoever
controls a service's environment could add an authority without any error.

Change (`host_net.c`): `load_system_roots` loads exactly `X509_get_default_cert_file()` (the
`cert.pem` compiled into `libcrypto`, `/opt/homebrew/etc/openssl@3/cert.pem` for Homebrew)
with `X509_STORE_load_file`; the environment variables are not read, and a missing or
unreadable file leaves the store empty, so verification fails (`-EPROTO`). Test builds
(`MK_RT_TESTING`, never a shipped runtime) can point the fixed file elsewhere through the
global `mk_rt_test_system_roots`, so the contract tests can still see a verified success.
Ch. 01 §6.4 and ch. 05 §2.3 (the trust-store row) describe the new rule; D-211 records it and
replaces D-160 for macOS and Linux.

The [Windows runtime](windows-services.md#tls-roles-and-trust) now selects Windows
ROOT directly. The loopback check supplies a temporary authority through
`SSL_CERT_FILE` and a hashed `SSL_CERT_DIR` separately and together. It requires
`os_tls_verified` to refuse that issuer. Applications can still supply the
issuer to `os_tls_client`.

Regression tests:

- `contracts.c`: with `SSL_CERT_FILE` naming the test root, `os_tls_verified` to the test
  server is now `-EPROTO` with the socket closed; the same with `SSL_CERT_DIR` naming a hashed
  directory that holds the root. With the test hook naming the root file it succeeds and
  echoes, and the D-209 name cases run through it as before.
- [`host-tls.sh`](../toolchain/package-tests/host-tls.sh) (first the test
  `tls13_alpn_leaf_and_failure_closes_socket`): the four verified modes (IP, DNS name, wrong name, no environment)
  and the `SSL_CERT_DIR` case must all be refused now; before, three of them were expected to
  succeed through the environment. This also means that test no longer exercises a verified
  success natively; the contract suite does, through the test hook.

Effect on programs: a program that relied on `SSL_CERT_FILE` to trust a private authority
through `os_tls_verified` now fails its handshakes and should name the authority to
`os_tls_client`. A search of the `.mkt` sources of `makoto` (libraries included) and
`niue-payments` for `os_tls_verified` found one caller outside the compiler's tests and
the Windows check script: the draft `std/drafts/l12/net.mkt`, whose verified connect now
trusts only the compiled-in file.

## `os_tcp_nodelay`: a stream can turn off Nagle's algorithm (D-213)

The tonic lane reported that the Rust gRPC and HTTP clients and servers set `TCP_NODELAY`
and the host runtime had no way to. Added, appended last in the 0.2 host table:

```
pub fn os_tcp_nodelay(h: i64, on: u8) -> i64
    uses net
    ensures (-4095 <= result && result <= -1) || (result == 0);
```

It takes a connected stream, plain or TLS (the upgrade keeps the socket). `on` 1 sets the
option, 0 clears it, and anything above 1 is `-EINVAL`. A listener, a file, a closed or a
forged handle is `-EBADF`. It never blocks and is never cancelled. Streams keep Nagle's
algorithm unless a program asks, so no existing program changes. A library calls it after
`os_connect`, `os_accept` or the TLS upgrade, as tonic and hyper do.

Implementation: `host_net.c` (`setsockopt(IPPROTO_TCP, TCP_NODELAY)` under the handle's
acquire and release, as `os_shutdown`), `rt_abi.h`, Windows `recipe/windows/net.h` (the same
call through Winsock; `setsockopt` was already an allowed `ws2_32` import) and
`recipe/windows/services.rs` (the generated object may reference `mk_os_tcp_nodelay`). The
Windows code was not compiled here.

Tests: `rows_nodelay` in `tests/host_contracts/contracts.c` (both ends start with the
option off; 64 rounds of set, clear and bad flags, each read back with `getsockopt` on the
descriptor found by its port pair, the other end unchanged; data still flows; `-EBADF` for
a listener, a file, a closed handle and handle 0) and one set on an upgraded TLS stream in
`server_round`. A runtime copy that never sets the option fails at the first read-back.
`kamotsu/tests/host.rs`: `tcp_nodelay_is_a_net_operation_that_promises_no_success` (the
range is provable, `r == 0` is refused with `K0201`, `net` is required, a 0.1 package does
not see it), the interpreter refusal (`K0507`), and the host additions example's new line
`nodelay 0 0 -22 -9` from a native run.

## `os_unix_connect` and `os_path_stat` (D-214)

Requested by Iroha lane E (`libraries/iroha_core_zk/NOTES.md`, "For the compiler lane"). The
Kagemusha issuer's attestation worker listens on a private Unix socket. Niue's Rust service
connects with `UnixStream::connect` and checks the socket file's owner uid, `mode & 0o077
== 0`, device, inode and canonical parent before and after the exchange. The host runtime
had TCP only, and `os_file_stat` needs a handle, which a socket file cannot give.

- `os_path_stat(path: &[u8], n: usize, out: &mut [u8]) -> i64` (`fs`) writes
  `os_file_stat`'s eight words (mode, owner, group, effective uid and gid, device, inode,
  links) for the object a path names, and returns 64. The path must be canonical and
  absolute, as for `os_open` modes 6 and 7, and no component may be a link, the last
  included (`-ELOOP`). The walk is the one those modes use (`openat2` with
  `RESOLVE_NO_SYMLINKS` on Linux, else one `O_NOFOLLOW` directory at a time), then an
  `fstatat(AT_SYMLINK_NOFOLLOW)` of the last component in its parent.
- `os_unix_connect(path: &[u8], n: usize, timeout_ms: u32) -> i64` (`net`) returns a
  stream handle, so `os_send`, `os_recv`, `os_shutdown`, `os_net_close` and the TLS
  upgrades work on it. `os_local_port` gives `-ENOTCONN`, and `os_tcp_nodelay` gives an
  error. The same path rule applies; the last component must be a socket (`-ENOTSOCK`); the
  whole path must fit `sun_path` (104 bytes on macOS, 108 on Linux; `-ENAMETOOLONG`).
  macOS has no public `connectat`, so the runtime checks the path, connects by name, and
  checks again. The second check must find the same device and inode, else the
  connection is closed with `-ESTALE`. A server that removes its socket file after
  accepting therefore fails this call. Residual gap: a process that can write to a
  directory on the path could, between the two checks, redirect the connection and restore
  the path. The issuer's rule (an owner-only parent) leaves that to the owner and root. A
  full listener queue (`EAGAIN` on Linux) is retried until the timeout.
- Windows: both return `-ENOTSUP` (`recipe/windows/net.h`, `fs.h`; not compiled here).
- Signatures as the lane asked, except that `os_path_stat` returns 64, as `os_file_stat`
  does, not 0.

With them the lane's `pending_host_unix_socket(path, frame, reply)` becomes: `os_path_stat`,
`os_unix_connect`, send the frame, read the 4-byte length and that many bytes,
`os_path_stat` again and compare the words, `os_net_close`.

Checks: the host-contract suite has new rows (`rows_unix`). They cover a connection with
bytes both ways and the same words before and after; links as the last and a middle
component; a file, a directory, and a file as a middle component; a missing name;
a socket file nobody listens on (`-ECONNREFUSED`); paths that are not canonical; bad
counts, NUL, a zero timeout, an overlong path; and the window and `-ENOBUFS` of
`os_path_stat`. They pass with ASan and UBSan in thread and task modes. A runtime copy that
does not refuse a link as the last component fails them at the link row (`-ENOTSOCK`
instead of `-ELOOP`). The example `examples/0.2/host_additions` calls both on every
argument, and its native test checks the words against `lstat` and connects to a listening
socket. The `-ESTALE` branch is not exercised (it needs a swap during the call), and
neither the Linux path nor Windows was run.

## `os_signal_wait`: a stop trigger (D-215)

Requested by the core and operator_gateway servers (their NOTES.md, "Requests to other
lanes"). actix-server stops gracefully on SIGTERM (30 s) and at once on SIGINT and SIGQUIT.
The ported servers stop gracefully once `stop` is called, but the runtime had no way to
notice a signal, so SIGTERM ended a shipped binary at once and lost requests in flight.

```
pub fn os_signal_wait(timeout_ms: u32) -> i64
    uses env
    ensures (-4095 <= result && result <= -1) || (result == 2 || result == 3 || result == 15);
```

- The result is the number of the next stop signal received: 2 (SIGINT), 3 (SIGQUIT) or 15
  (SIGTERM). Otherwise `-ETIMEDOUT` when `timeout_ms` passes, `-ECANCELED` for a cancelled
  task, or `-EINVAL` for a timeout above `INT_MAX`. A timeout of 0 does not wait.
- The first call installs one handler for the three signals, with `SA_RESTART`, kept for
  the life of the process. The handler only writes the number as one byte to a
  non-blocking, close-on-exec pipe (`write(2)` is async-signal-safe; it saves and restores
  `errno`). A waiter reads the next byte: each signal is reported once, to one waiter, in
  arrival order. Each wait uses its own duplicate of the read end, because a reactor keys
  registrations on the descriptor and two waiters on one worker must not share one. In a
  task the wait suspends only the task.
- Before the first call the signals keep their action, so a SIGTERM then still ends the
  process at once. After it they no longer end the process. The pattern (the example
  `examples/0.2/stop_signal`): call `os_signal_wait(0)` at start-up, before reporting
  readiness, then keep a task waiting; on 15 call the server's graceful `stop`, and on 2 or
  3, or on a second signal during the graceful period, stop at once.
- A same signal sent again while the first is still pending merges with it (POSIX).
  The pipe holds thousands of unread signals; beyond that the newest is dropped.
- Windows: `-ENOTSUP` (`recipe/windows/services.c`; not compiled here).

Checks:
- Host-contract rows (`rows_signal`, group `signal`). Thread mode covers:
  - the refused timeouts, which install nothing (the dispositions are compared before
    and after);
  - installation with `SA_RESTART`;
  - a timeout;
  - each of the three signals sent with `kill(getpid(), …)` from another thread while the
    wait blocks;
  - two raised signals reported in order;
  - a timeout of 0 reporting a signal already received;
  - 100 waits leaving no descriptor open.

  Tasks mode adds two waiting tasks and one SIGTERM (exactly one task gets it, the other
  times out) and a cancelled waiter. All rows pass in the plain, ASan+UBSan and TSan
  builds, in both modes. A runtime copy whose handler reports SIGQUIT as SIGINT fails at
  the SIGQUIT row ("rc is 2, expected sig = 3").
- `kamotsu/tests/host.rs`:
  - `signal_wait_reports_only_the_three_stop_signals` shows that the range is provable,
    that 9 is excluded, and that no particular signal or failure is promised (K0201). It
    also checks the `env` charge (E0700) and the 0.1 refusal.
  - The interpreter refuses the call.
  - `stop_signals_reach_a_waiting_program_by_pid` (native, `--ignored`) builds the example
    debug and release. It sends SIGTERM, SIGTERM then SIGINT, SIGINT, and SIGQUIT with
    `kill -<SIG> <pid>`, and checks the printed lines and exit status 0.

Standard input and workers. The operator gateway found that a task blocked reading
standard input held one of the four workers, and every fourth connection timed out. The
cause is `read_byte`. The emitter calls `fgetc(stdin)` directly in the calling thread
(`crates/makoto-cgen/src/emit.rs`, `Intrinsic::ReadByte`), outside the task runtime.
Because tasks do not migrate and each worker accepts its own connections, that worker's
tasks and connections wait. Console output also writes through stdio in the calling
thread. The host operations do not do this: network waits, sleeps, joins and
`os_signal_wait` suspend the task, and file calls and name resolution run on the blocking
pool. That is the intent of D-186 ("a blocking intrinsic suspends the calling task, not
its thread"), so the console intrinsics are an exception that had not been written down.
It is now documented in ch. 01 (`read_byte`) and ch. 05 ("What holds a worker"), together
with the fact that computation such as `os_argon2id` also runs on the worker. The proposal
for the owner (not made) is that, in programs with `thread`, `read_byte` goes through the
blocking pool (`mk_rt_offload`), as file reads do. Core semantics would not change, only
the emitted call.

## `#[clear_registers]` for secret-handling entry points (D-212)

Requested for p256's entries: a library marks a function so that its C definition carries
`zero_call_used_regs("all")`.

- **Source and Core.** `#[clear_registers]` on an exec function definition (on the
  implementation when there is a separate contract), no arguments, recursive functions
  allowed, not with `#[inline(always)]` (`E0117` in the parser, and the
  validator refuses both flags together). A 0.1 package refuses it. Core records
  `clear_registers: true`; the field is omitted when false, so the Core and digest of every
  function without it are unchanged (the 0.1 suite's recorded digests still match). The
  attribute is part of the Core digest, so a build that dropped it would be a different
  program.
- **Back end.** The function is emitted
  `static __attribute__((noinline, disable_tail_calls, zero_call_used_regs("all")))` in
  checked and release builds. `noinline` matters: an inlined copy loses the clearing.
  `disable_tail_calls` matters too: clang clears before a tail call, and the callee then
  returns straight to the caller without clearing. p256 without its stack scrub shows it:
  `secret_valid_entry` ends in `b` to its worker, and 10 secret words stay in `x9`–`x11`,
  `q0` and `q1`; with `disable_tail_calls` there are none. The unit then carries a guard
  after the other preludes that stops the C compiler with `#error` unless it is clang with
  both attributes and the target is x86-64 or AArch64. The target test is needed because
  Apple clang 21 accepts the attribute for 32-bit ARM, even with `-Werror`, and clears
  nothing there. Requiring clang is no loss: every recipe compiles with clang. The recipe's translation-unit screen accepts exactly that declaration
  prefix and the guard only in its prelude slot. `executable_identity` and the 0.1
  recognisers skip such functions.
- **What is cleared** (Apple clang 21.0.0, `-O3`, a function using 128-bit products and a
  32-byte copy, the epilogue read from the assembly): AArch64 macOS and Windows `x1`–`x17`,
  `v0`–`v7` and `v16`–`v31` (full 128-bit registers); AArch64 Linux the same plus `x18`;
  x86-64 System V `rcx`, `rdx`, `rsi`, `rdi`, `r8`–`r11`, `xmm0`–`xmm15` and the x87 stack;
  x86-64 Windows `rcx`, `rdx`, `r8`–`r11`, `xmm0`–`xmm5` and the x87 stack. Not cleared: the
  result registers, callee-saved registers (restored to the caller's values), the upper
  halves of AArch64 `v8`–`v15` (only their low halves are callee-saved) and of x86-64
  `ymm`/`zmm` registers (no AVX code is generated for the recipe's `-march=x86-64`), the
  flags, and memory. The stack stays the program's job (p256's `scrub_stack`).
- **Compilers.** Clang only (`disable_tail_calls` is a clang attribute; the guard refuses
  any other compiler). From memory of the release notes, not checked here: upstream clang
  has `zero_call_used_regs` since about 15. Only Apple clang 21 was available and tested
  here. The Linux recipes use Debian's `/usr/bin/clang` without a pinned version;
  a version without the attribute stops at the guard instead of building without it. GCC
  is refused by the guard. Residual gap: clang's `__has_attribute(zero_call_used_regs)` is not
  target-specific (the 32-bit ARM case shows it is true where nothing is cleared), so a
  clang whose AArch64 or x86-64 back end predates the clearing would pass the guard and
  clear nothing. The macOS recipe's measured Xcode clang is the one checked here. For the
  Linux recipes the owner can pin a minimum `__clang_major__` in the guard once the
  recipe's clang is known, or check the epilogues of a built program as was done here.
- **Measurements on p256** are in the Verification section.
- **What p256 would add** (p256 is another lane's package, so it is not edited here):
  `#[clear_registers]` on the line before each of `secret_valid_entry`, `public_key_entry`,
  `sign_entry`, `nonce_entry` and `sign_rfc6979_entry` in `src/p256.mkt`, built with a
  toolchain that has D-212. The frozen toolchain refuses the attribute. In
  `conformance/stack_residue.py`, the assertion that its own `zero_call_used_regs`
  variant changed the C must accept C that already carries the attribute. Otherwise the
  script stops before measuring. With both changes, its "registers after the calls"
  report goes from 6 secret words to 0 in release.

## Findings written up, not changed

### `kamotsu build` prints the artifact digest, not the file's SHA-256

Reported by the fi_core lane and the coordinator at 13:26. `kamotsu build` printed
`cc linked …/niue_fi_core (3845144 bytes, sha256:ded3fdcb…)`, while `shasum -a 256` of the
same file gave `ccf9227e…`, with the same size. Nothing changes the file after the value
is taken. The value is the domain-separated artifact digest of ch. 05 ("Every digest is
domain-separated": SHA-256 of `makoto.artifact.v1\0` followed by the file's bytes),
computed in `crates/makoto-cgen/src/recipe.rs` `publish` and printed by
`crates/kamotsu/src/commands/build.rs:63`. I checked this on a debug build of
`repro/c0713/openfile` with the frozen compiler:
- the printed digest was `sha256:6e19d8c3…`;
- Python's `sha256(b"makoto.artifact.v1\0" + bytes)` gave `6e19d8c3…`, the same;
- `shasum -a 256` gave `7eee5ae1…`;
- `codesign -dv` shows `flags=0x20002(adhoc,linker-signed)`, so the ad hoc signature
  is the linker's own and is already in the bytes that were hashed.

Which to carry:
- The Ofuda's `artifact.digest` and `kamotsu verify` use the domain-separated form
  (`certify.rs:379`, `verify.rs:466`). A release record therefore carries the printed
  value.
- A pin read by tools outside the toolchain (deploy manifests, `shasum`) should carry
  the plain SHA-256 and say so.

The message is correct by the chapter's notation but misleading on a command line. A
one-line fix for the owner: print `artifact digest sha256:…` (or add the plain
`file sha256:…`) in `build.rs:63`. Not changed here.

### A linear value captured by `task::spawn` is dropped when the spawn fails

Reproduction (frozen compiler; the package is `target/services-build/repro/spawn`):
`#[linear] struct Handle { fd: u64 }`, consumed only by `fn close(h: Handle) -> u8`, then
`let h: Handle = Handle { fd: 7 };` and
`match task::spawn(move || close(h)) { Ok(t) => task_join(t), Err(_) => … }` (with
`use std::task;`; the closure lifter needs the capture's declared type, and without either
the front end answers `E0207`). Re-run on 2026-12-19: `check` passes ("3 functions",
nothing open). `run` prints `close 7`. `run --alloc-fail-at 1` takes the `Err` arm with no
diagnostic and prints only `spawn failed`: `close` never runs. Inside `Err`, `h` has been
moved into the closure, so the program cannot close it either. The native build prints
`close 7` (the native runtime has no allocation-failure injection to show the other path).

Where it happens:

- Language: 03-core §6.2 (`Spawn`) says that when the runtime cannot allocate the task "the
  moved arguments are then dropped". The same section says a linear local "may not be the
  place of a `Drop`" and lists `Spawn` among the moves that consume it. The two rules
  contradict each other for linear arguments.
- Front end: `crates/makoto-front/src/conc.rs` lowers the closure's captures to the
  `Spawn` operands (`StmtKind::Spawn { dst, callee, args }`, around line 286). The ownership
  checker counts the move into `Spawn` as the consumption. Both arms of the resulting
  `Result<Task<R>, AllocError>` then see the capture as gone.
- Native code: `crates/makoto-cgen/src/emit_02.rs`, `spawn()`. In the `if (!task)` block the
  generated C runs `glue.release` on each argument in the task block, then frees the block.
  For a linear struct of integers, and for `Task`, the glue has no release
  (`drop_glue.rs` line 21), so the value is discarded. A socket handle in such a struct leaks
  its descriptor.
- Interpreter: `crates/makoto-interp/src/exec.rs`, `spawn()`. On failure it stores `None`
  and drops the evaluated parameters.

This is a soundness gap in what linearity promises (every linear value is consumed exactly
once by a consuming operation). It is not a memory-safety gap: nothing is used after
release. Echo is not affected, because its connection is an `i64` that the `Err` arm closes.
`libraries/tokio/src/joinset.spec.mkt` already documents the loss of its linear `Slot` and
works around it with `spawn_failed(id)`.

Options, with what each costs:

| Option | What changes | Cost |
| --- | --- | --- |
| (a) hand the environment back: `Spawn`'s `dst` becomes `Result(Task(R), Env)`; the surface offers the unspawned closure, which the caller must consume (call it inline, or take it apart) | Core rule and validator, front-end lowering and typing of `spawn`, Ukehi and the native linear checker (both out of this lane's scope), code generator copy-back from the block, interpreter, ch. 03 and ch. 09 | large; also touches the proof checker |
| (b) refuse linear captures in `task::spawn` | one front-end check where `conc.rs` computes the captures, a Core validator rule for `Spawn` operands, a new error code, spec text | small (about a day). Spawn is always fallible, so this forbids every linear capture: the joinset `Slot` and any `std::net::TcpStream` server would need restructuring |
| (c) a destructor path: each linear type names its consumer, and the failure path calls it | a new language feature (declared consumers for linear types), an exception to "may not be the place of a `Drop`", code generator and interpreter calls, proof rules for the implicit call (effects, partiality) | large |
| (d) reserve, then spawn without failure: `task::reserve() -> Result<Permit, AllocError>`, then `permit.spawn(move || …) -> Task<R>` | runtime split of `mk_rt_spawn` into reservation and start, a linear `Permit` type, a `Spawn` form that consumes a permit and cannot fail, code generator, interpreter, a small Ukehi rule | moderate (several days); the fallible form stays for non-linear captures |

Recommendation: do (d) and (b) together. (b) alone would forbid linear captures that
services need. With (d) a linear value is moved into a task only after the task's memory is
held, so the failure that drops it no longer exists. The fallible `task::spawn` then refuses
linear captures, with a diagnostic that points to `reserve`. Until then, correct 03-core §6.2
to say that a failed spawn discards its arguments without consuming them, and that a linear
capture is therefore lost. That is today's behaviour. No language semantics were changed in
this lane.

### Sanitizer qualification and suites with unharnessed cases

See compiler fix 3. The `K0102` refusal itself follows ch. 05 §11.3 ("A skipped case, an
empty suite or an unexpected runtime diagnostic fails qualification"). Packages that depend
on `libraries/tokio` have cases whose values hold `Shared` or linear values. The native
harness cannot build those (`K0506`), so such a package still fails sanitizer
qualification. ThreadSanitizer now runs over the cases that do have a harness and reports
any race it finds. Changing the qualification rule, for example to "qualifies when every
harnessed case passes and each skipped case is listed", is an owner decision.

### Examples over linear or `Shared` values are not run natively (`K0506`)

Reported by the reqwest and websocket lanes: 120 of 472 cases in `libraries/reqwest` and
135 of 508 in `libraries/websocket` are "not run natively", most of them tokio's examples.
By the reqwest lane's count, 82 say "cannot manufacture a linear resource", 20 "a linear
result needs an explicit consumer", and 18 involve `Shared<..>`. Where each comes from, in
`crates/kamotsu/src/native/harness.rs` (each case is a Core function that builds the
arguments, calls the function, prints the observations, then cleans up):

- `Gen::value` refuses any value of a `#[linear]` struct (line 411), by policy. Core itself
  allows `Rvalue::Struct` of a linear type in any function; the restriction to the defining
  module is a surface rule.
- `Gen::observe` refuses a linear struct type (line 586) and has no arm for `Shared`, `Mutex`,
  `Atomic` or `Task`. The observer is generated from the result's static type, so
  `listen([], 8080, 16) admits Err(…)` is refused for `Result<TcpListener, NetError>` even
  though the interpreter's result holds no listener.
- `call_and_observe` refuses when a value the harness still owns afterwards (the result,
  or a `&`/`&mut` argument) is linear (line 744): Core forbids a `Drop` of a linear value
  (E0923) and the harness knows no consuming function.
- `Gen::value` has no arm for `Value::Shared` or `Value::Mutex`.

What it would take, by part:

| Option | Covers | What changes | Semantics |
| --- | --- | --- | --- |
| (A) `Shared` and cells in the harness: build a `Shared` with `shared_try_new` and a `Mutex` with `mutex_new` (as `boxes.rs` builds a `Box`), observe `Shared` through `Proj::Deref` guarded by the interpreter's output shape (as `observe_box`), print `<mutex>`, `<atomic>`, `<task>` as `render` does | the 18 `Shared` cases, and the `Shared` inside tokio's linear handles once (C) is done | `harness.rs` only; about one to two days with tests | none: test infrastructure, the same as the `Box` support |
| (B) linear results observed by variant: move the result into a `Switch`; arms whose payload holds no linear value print as now; an arm that would hold a linear value prints a token and ends in `Unreachable`, as the allocation-failure arm of `boxed` does. If the native run takes that arm, the checked build faults and the comparison reports a disagreement | the linear-result cases whose interpreter result is a non-linear variant (an `Err`), which the examples quoted by the lanes are | `harness.rs` only; about one day | none |
| (C) manufacture and consume single-field linear structs: build the struct from the example's value (`Rvalue::Struct`), and consume what the harness still owns afterwards with Core `Unpack` (03-core §6, single-field linear structs only), dropping the field if it owns anything | most of the 82, and the linear results whose interpreter result does hold a resource; each of the 11 linear types in tokio, reqwest and websocket has one field | `harness.rs` only; about two to three days. Multi-field linear structs stay refused (Core has no consumer for them) | the harness would do in Core what the surface allows only inside the type's module. Nothing proved changes and the program is not touched, but a native run then passes forged handles (`TcpStream { handle: 7 }`) to the real host, where the interpreter passes them to its model. A forged handle is normally `-EBADF` in both, but a handle the case itself opens first could alias it. A resource the call really opens is not closed: it lives until the case's process exits (each case runs in its own process). Owner decision |
| (D) declared consumers: each linear type names its consuming function, which the harness (and a failed spawn, option (c) of the spawn finding) calls | all linear cases | a language feature: syntax, Komainu, Core, Ukehi, the code generator, the interpreter | yes; large |
| (E) no compiler change: the libraries add `#[test]` functions that build these values through the public API and consume them | whatever the authors write | library work | none |

Recommendation: (A) and (B) now (no semantic question), then (C) if the owner accepts the
forged-handle consequence. With (A), (B) and (C), tokio's examples would run natively, and
`test --native --sanitize` (compiler fix 3) would qualify those suites under the existing
rule, without owner decision 4. None of this was implemented in this lane.

### Other lanes' notes, recorded

- 128-bit example values in the native harness: fixed, see compiler fix 5.
- A dependency's `#[test]` functions are charged to every package that depends on it
  (websocket lane: tokio's tests print, so websocket needs `io` though it never prints,
  `E0701`). Reproduced on both compilers (`target/services-build/repro/deptest`): an app
  with no capabilities, depending on a library whose `#[test]` prints, fails with
  "`dbl::twice_prints` uses `io`". Ordinary dependencies are charged in full by ch. 01 §5.2,
  and D-207 did not change that. Charging only the functions a package can reach from its own functions, as
  D-207 does for `std`, would remove this, and it is safe for the same reason (a caller
  declares its callees' effects), but it changes §5.2 and the `used` set of certificates.
  Owner decision 10. Not changed.
- `print_str` does not flush, and `println` does. This is as specified: 01 §6.4 and ch. 05
  say only `println()` flushes, and the fault path flushes what is buffered. A program that
  must show partial output before blocking should call `println()`. Not changed.
- `os_listen` with an IPv6 literal: `host_net.c` resolves the host with
  `getaddrinfo(AF_UNSPEC, AI_PASSIVE | AI_NUMERICSERV)` and does not set `IPV6_V6ONLY`.
  `"::1"` and `"::"` listen. The bracketed URL form `"[::1]"` is not an address, and the
  resolution failure gives `-EHOSTUNREACH`. Checked on macOS by
  `services_host_additions_run_natively_on_real_files` (`::1`, `::` and `127.0.0.1` bind a
  port; `[::1]` gives −65). Not changed.

### Proposal: an opt-in report for examples whose observed outcome differs

`kamotsu test` passes an example the contract admits even when the interpreter observes a
different outcome than the one stated (ch. 02 §10.2: an example is checked against the
contract). It prints "result differs" and the JSON record has
`"stated_outcome_matches": false`. That is specified and stays. Proposed, as an option the
owner may add: `kamotsu test --stated-outcomes=require` (and a manifest key of the same
name) keeps every pass and failure, then exits non-zero with a new code if any example's
observed outcome differs and the example is not marked. A marker on an example
(`#[environment] example …`) says its outcome is decided by the environment (randomness,
clocks, host calls the contract leaves open); the mode reports it as not compared. Over the
twelve recorded kernels (389 examples, counted on copies), exactly one example differs:
money/amount `amount::@example16` states `out[3] = 0` after `format(550, …) == 3`, where
`format` leaves its own `'0'` beyond the returned length, which the contract leaves open. The
mode changes no proof, digest or recorded Ofuda; it is a report.

### File metadata on an open descriptor (already present)

The fi_admin tools' `pending_host_fs_metadata` and Kasumi's `ClientProfile` loader need
type, owner, mode, link count and size of the file they read, plus the effective uid, from
the descriptor they read. That is `os_open(path, n, 0)` (with `O_NOFOLLOW` and
`O_NONBLOCK`: a final link is `-ELOOP`, anything but a regular file `-EINVAL`), then
`os_file_stat` (mode, owner, group, effective uid and gid, device, inode, links) and
`os_file_snapshot` (device, inode, links, size, modification and change times) on that
handle, both `fstat` of the same descriptor. The frozen compiler lacks `os_file_stat` and
modes 6 and 7. A proved reader with Kasumi's checks ran on a throwaway directory:
`target/services-build/repro/fsmeta`.

## Remaining gaps for the service ports (not in this lane)

From the port notes: `fchmod` on a handle, `F_FULLFSYNC` on macOS, rename without replace,
reopen and truncate of a handle. The H-table in ch. 04 §9.12 needs seven rows
(`os_harden_process`: `env`, `cr = 0`, no window; `os_file_stat`: `fs`, `cr = 64`, window
`[0, 64)`; `os_tls_server_no_client_auth` and `os_tcp_nodelay`: `net`, `cr = 0`, no window;
`os_unix_connect`: `net`, `cr = 1`, no window; `os_path_stat`: `fs`, `cr = 64`, window
`[0, 64)`; `os_signal_wait`: `env`, result 2, 3 or 15, no window).

The tools lane's table of host file system needs (`niue-makoto/services/tools/PORT-MAP.md`,
"Host filesystem calls each tool needs"), against what exists after D-214:
- `symlink_metadata` (five tools): `os_path_stat`. `is_file` comes from the type bits. For
  `len`, open the file (mode 6, or 0) and read word 3 of `os_file_snapshot`. A tool that
  then reads the file checks the opened handle: `os_file_stat` compares word for word with
  the path's words.
- `OpenOptions` with `O_NOFOLLOW`, `File::open` then `metadata`, `iroha_fs` custody reads:
  `os_open` (every mode adds `O_NOFOLLOW`; mode 4 is owner-only; mode 6 follows no link
  anywhere), `os_file_stat`, `os_file_snapshot`.
- `create_new` with mode 0600, `sync_all`, `create_dir`, `write`: `os_open` modes 1 and 5
  (`O_EXCL`, 0600), `os_sync` (a directory handle too), `os_mkdir` (0700), `os_write`.
- Not covered:
  - `rename` (validation_fee_parliament_evidence_verify, as the last step of an atomic
    write). The smallest addition would be `os_rename(src, n, dst, m) -> i64` (`fs`, a
    status, `renameat` with both paths canonical and link-free like mode 6), not made
    without a request.
  - `canonicalize` (kotodama_deploy, parliament_evidence_verify, localnet_seed). It
    resolves links, which the custody rule refuses. A port can require canonical
    absolute paths and open them with modes 6 and 7. If relative command-line paths must
    keep working, the program needs the working directory: an `os_cwd(out) -> i64` would
    be the smallest addition, also not made.

fi_admin's `pending_host_fs_metadata` and Kasumi's profile loader are served by the
descriptor calls (above, "File metadata on an open descriptor"). The enrollment transport
uses `os_path_stat` and `os_unix_connect` (below). `kotowari/04-verification.md` has another session's uncommitted edits, so this
lane did not edit it. `rt_abi.h` is an input of the Windows provider inventory, so
provisioned Windows crypto providers must be provisioned again. D-208 also changes
`recipe/windows/net.h`, which the Windows services recipe embeds and measures, so the
measured Windows runtime changes with it.

## Host operations: the frozen runtime and the lane builds

Read from `std/intrinsics.spec.mkt` and `crates/makoto-core/src/host.rs` at d5d61bd
(44 host operations) and in the lane tree (51).

| Operation | In the frozen compiler (`target/head-d5d61bd`) | Only in later lane builds (first build that has it) |
| --- | --- | --- |
| `os_listen` | yes | — |
| `os_accept` | yes | — |
| file open | `os_open` modes 0–5; modes 6 and 7 compile but return -EINVAL | modes 6 and 7 (no symlink in any component): services-0.2 (D-206) |
| file read | `os_read`, `os_read_at` | — |
| file write | `os_write` | — |
| file sync | `os_sync` | — |
| file rename | no (only `os_link` and `os_unlink`, which together are not atomic) | no build has it; `os_rename` is a proposal |
| `os_file_stat` | no (E0330); `os_file_snapshot` is there | services-0.2 (D-206) |
| `os_path_stat` | no | bin-r10 (D-214) |
| `os_unix_connect` | no | bin-r10 (D-214) |
| `os_signal_wait` | no | bin-r11 (D-215); usable from bin-r12, because bin-r11's clause gives U0008 |
| `TCP_NODELAY` | no | `os_tcp_nodelay`: bin-r9 (D-213) |
| clock | `os_steady_ms`, `os_unix_seconds`, `os_unix_ms`, `os_sleep_ms`, `os_sleep_until` | none added |
| random | `os_random` | none added |

Also only in lane builds: `os_harden_process` (services-0.2, D-206) and
`os_tls_server_no_client_auth` (bin-r9, D-210).

## Adoption order (recommendation, 13:30)

Sizes are lines added/removed, from `git diff` of the lane's files. Where one file
carries several changes (host.rs, host_io.c, host_net.c, contracts.c,
kamotsu/tests/host.rs), each hunk was assigned by its content, so those sizes are
approximate to some tens of lines. Order: fixes that change no accepted program first,
then the TLS security fixes, then the additive host operations, then the one Core and
language change.

1. **D-207**, E0701 only for reached `std` functions (compiler fix 4).
   - Size: source +69/−11 in 3 files; tests about +200.
   - Tests: `tests_02::only_reached_functions_of_the_carried_std_are_charged`,
     `host.rs::a_package_is_charged_only_for_the_std_functions_it_reaches`, and the two
     tests in `carried_std.rs`.
   - Unblocks: every 0.2 graph in which one package names `std::string`,
     `std::collections`, `std::env` or `std::net` (fi_models W4, fi_store, kasumi_client,
     h2's extra `alloc` grant).
   - Alone: `bin-d207`.
2. **Compiler fix 6**, the `mk_s128` clash.
   - Size: source about +14 (int128.rs); tests +431 (type_names.rs, fixed_names.rs).
   - Unblocks: fi_bank and fi_auth can drop their padding modules.
   - Alone: `bin-s128`.
3. **Compiler fix 1**, a `loop` with no `break`.
   - Size: source +8 (control.rs); tests about +70.
   - Unblocks: loops left only by `return` (websocket, services).
4. **Compiler fix 2**, `vec_extend_from_slice` from a constant.
   - Size: source +21 (emit_02.rs); tests about +76.
5. **Compiler fix 5**, 128-bit example values in the native harness.
   - Size: source about +154 (harness.rs, int128.rs); tests about +126.
   - Unblocks: core_fees' examples natively.
6. **Compiler fix 3**, sanitizers run every harnessed case before refusing.
   - Size: source about +29/−4; tests about +92.
7. **D-208**, an empty TLS trust list is refused. Security.
   - Size: source about +13/−10. Tests: the contract TLS rows.
8. **D-209**, TLS names from subjectAltName only. Security.
   - Size: source about +10, Windows included.
9. **D-211**, `os_tls_verified` trusts one fixed file. Security.
   - Size: source about +30/−12; tests about +55.
10. **D-210**, `os_tls_server` needs a CA, plus `os_tls_server_no_client_auth`.
    - Size: source about +49; tests about +114.
    - Unblocks: TLS servers without client certificates (tokio, actix_web).
11. **D-206 with compiler fix 7**, adopted together:
    - What: `os_harden_process`, `os_file_stat`, and `os_open` modes 6 and 7.
    - Size: source about +166, plus fix 7's list (+19/−13 in recipe.rs); tests about
      +326 and the example.
    - Unblocks: niue-core's process hardening, and custody checks of key files (fi_admin,
      the tools, iroha_fs).
    - Without fix 7 every release build that calls `os_open` is refused.
12. **D-213**, `os_tcp_nodelay`.
    - Size: source about +36; tests about +109.
    - Unblocks: request latency parity (tonic, kasumi).
13. **D-214**, `os_unix_connect` and `os_path_stat`.
    - Size: source about +222; tests about +387.
    - Unblocks: the Kagemusha attestation worker transport (Iroha lane E), and the tools'
      `symlink_metadata`.
14. **D-215**, `os_signal_wait`.
    - Size: source about +209; tests about +305 and the example.
    - Unblocks: graceful stop for core and operator_gateway.
15. **D-212**, `#[clear_registers]`.
    - Size: source about +69 across syntax, core, validate and cgen; tests about +43.
    - Unblocks: p256's register hygiene.
    - Last because it adds a Core field and a back-end attribute, and so needs the most
      review.

The single build to adopt is `target/services-build/bin-r12`. It contains all of the
above: kamotsu sha256 `9ee72f3e2ce14d2063c841b14122eb4b97239ad18633a93c62fed842a75c819a`,
makotoc sha256 `6914612117446d38f382cd0ea7a5ecf4295905fa7cef1f0f8544df0a39f3c854`. Its
round is in the Verification section. Do not adopt these earlier lane builds:
- `services-0.2`, `bin-r9` and `bin-r10` refuse a release build of any program that
  calls `os_open` (fix 7).
- `bin-r11` refuses any package that calls `os_signal_wait`. Its contract clause was
  outside the H2 shape (U0008), and only `std/intrinsics.spec.mkt` changed between r11
  and r12.

## Owner decisions

1. `os_harden_process` is charged to `env` (not a new effect).
2. `os_harden_process` returns `-ENOTSUP` on macOS and Windows, never 0. A service that
   requires hardening refuses to start there.
3. The fix for linear captures of a failed spawn (recommended: (d) with (b), plus the
   ch. 03 correction now).
4. Whether a sanitizer pass may qualify a suite that has unharnessed cases.
5. D-207 changes the `capabilities.used` set of certificates, and the `functions` list of
   `kamotsu audit`, for a package that links `std` functions it does not reach (fewer
   effects and functions listed). Accept, or keep both as before and change only the
   `E0701` check.
6. D-210, done on the review-fix lane's request (option (b) of the earlier list, with the
   operation named `os_tls_server_no_client_auth` to match tokio): an empty `ca_pem` in
   `os_tls_server` is now `-EINVAL`, which changes a released operation's behaviour (within
   its contract). Accept, or keep the empty-CA meaning and only add the new operation.
   Tokio must move `tls_server_no_client_auth` to the new operation before it is built with
   this toolchain.
7. D-211, done on the same request (option (b) of the earlier list): `os_tls_verified` reads
   only the compiled-in `cert.pem` on macOS and Linux and ignores `SSL_CERT_FILE` and
   `SSL_CERT_DIR`, even for processes that are not set-user-ID. The store then follows the
   build host's OpenSSL layout, and a test authority can only be installed through the
   test-build hook. Accept, or choose (c), refusing `os_tls_verified` in service profiles.
8. D-209 refuses TLS peers named only by their subject CN or by a partial wildcard, also
   for 0.1 programs built with this toolchain. Accept, or limit it to the 0.2 profile.
9. Native examples over linear values: option (C) of the `K0506` finding (the harness
   builds and `Unpack`s single-field linear structs, with forged handles reaching the real
   host), or (D), or neither. (A) and (B) need no decision.
10. Whether a dependency's functions that the package cannot reach (its `#[test]`s in
    particular) should stop being charged, as D-207 does for `std` (ch. 01 §5.2).
11. D-210 and D-211 also apply to programs of the 0.1 profile built with this toolchain
    (`os_tls_server` and `os_tls_verified` are 0.1 operations). Accept, or limit them to the
    0.2 profile.
12. Resolved for Windows. `os_tls_verified` uses Windows ROOT without requiring
    users to install a separate PEM file or configure environment variables (D-211).
13. Adopt the `mk_s128` fix (compiler fix 6). It is ready on its own, in
    `target/services-build/bin-s128`, independent of every other change here; fi_bank and
    fi_auth keep their padding modules until it is adopted.
14. D-212 `#[clear_registers]`: adopt; it limits the attribute to clang (every recipe uses
    clang). For the Linux recipes, whose clang version is not pinned, decide whether to pin
    a minimum `__clang_major__` in the guard.
15. D-213 `os_tcp_nodelay`: adopt as an explicit call, leaving Nagle's algorithm on by
    default, or turn it off on every stream instead (what tonic does by default), which
    changes every existing program's traffic.
16. An opt-in report mode for examples whose observed outcome differs from the stated one
    (proposal below); text only, nothing implemented.
17. D-214: accept the check, connect, check scheme on macOS (no public `connectat`) with its
    residual gap, or ask for a stronger form (a per-thread working directory through a
    private macOS call, or `/proc/self/fd` on Linux only); and whether `os_rename` and
    `os_cwd` should follow for the tools.
18. Whether the native witness store key should name the checker rather than the whole
    toolchain. Today any toolchain source change, even in the C back end, empties the
    store for the new build (compiler fix 6 measured it). Witnesses are replayed either
    way, so this is a cache rule, not a trust question.
19. D-215: the stop-signal design. Points to decide:
    - the fixed set SIGINT, SIGQUIT and SIGTERM;
    - installation at the first call, kept for life;
    - a handler that is installed over an inherited ignore, as tokio does;
    - `env` as the effect.
20. Whether `read_byte` should go through the blocking pool in programs with
    `thread` (proposal above). Today it holds a worker, which is now documented.
21. Compiler fix 7: the nine libSystem names added to `RUNTIME_IMPORTS`. They widen
    the macOS release import list.


## Verification (2026-12-19)

Every build and test ran on the clean snapshot `target/services-build/src`: `git archive` of
the base commit, plus only the files `target/services-build/sync.sh` lists, so other
sessions' uncommitted edits were not built. Cargo ran with `--release --offline --locked`
and `CARGO_TARGET_DIR=target/services-build/target`. Logs are in `target/services-build`.

These tables record runs of the Rust compiler of that date, with the commands of that
time. In this source tree the tests of these crates have their counterparts in Makoto:

```sh
sh toolchain/driver/build.sh target/toolchain/makoto-seed target/makoto
sh toolchain/check-tools.sh target/toolchain/makoto-seed syntax core front validate interp obligations cgen
sh toolchain/package-tests/check.sh target/toolchain/makoto-seed host-additions host-checks \
    host-crypto host-files host-memory host-promises host-release host-signals host-tests \
    host-tls std-reach example-norito service-digests c-crc c-scan carried-std
bash crates/makoto-cgen/tests/runtime/run.sh
```

The table below is the 10:3x round (D-206 to D-208). The final round (round 12), with every
change in this document, follows it, then the earlier round 9.

| What | Command | Result |
| --- | --- | --- |
| build | `cargo build -p kamotsu -p makotoc` | passes |
| reproductions | `repro/run.sh` with the frozen compiler (`target/head-d5d61bd`) and with this build | each fault above reproduces on the frozen compiler and is gone on this build; the spawn finding is unchanged by design |
| unit tests of the touched crates | `cargo test -p makoto-core -p makoto-front -p makoto-cgen -p makoto-interp -p makoto-validate --lib` | 17, 190, 131 (1 ignored: Windows LLVM tools), 50, 52 passed, 0 failed |
| workspace except kamotsu | `cargo test --workspace --exclude kamotsu --no-fail-fast` | 1201 passed, 3 ignored, 1 failed: `ukehi --test closed_test` `tests_with_ghost_proofs_effects_or_partial_execution_remain_modular` (E0909, scratch without `alloc`). The committed tree alone (`git archive HEAD`, own target directory) fails the same test the same way, so it predates this lane |
| code generator after D-208 | `cargo test -p makoto-cgen --lib` | 131 passed, 1 ignored |
| kamotsu | `cargo test -p kamotsu --lib --test …` (every target except `crc_loop` and `utf8_words`) | 958 passed, 140 ignored, 3 failed. The three failures (`norito`, and two in `services_digests`) need `libraries/norito`, which is not committed |
| kamotsu, tests that need libraries | `cargo test -p kamotsu --test norito --test services_digests --test crc_loop --test utf8_words`, with the pinned trees of `norito`, `sha2` and `simdutf8` (`git archive` of each revision in `libraries/sources.toml`) copied into the snapshot for the run and removed after | 19 passed, 0 failed, including `s2_22_the_01_suite_keeps_its_core_digests`: the Core digests of the 0.1 suite are unchanged |
| ignored host tests | `cargo test -p kamotsu --test host -- --ignored` | 12 passed, 1 failed: `native_crypto_matches_vectors_and_independent_openssl_cli` needs a static blst archive (`MAKOTO_BLST_PREFIX`), which this machine lacks. All five native tests of this lane pass, and so do the TLS tests (`tls13_alpn_leaf_and_failure_closes_socket`, `silent_tls_peer_obeys_deadline`) |
| C runtime and host contracts | `bash crates/makoto-cgen/tests/runtime/run.sh` | all runs pass: scheduler, snapshot and world tests, and the host-contract suite in thread and task modes, each plain, ASan with UBSan, and TSan, plus the x86-64 runs under Rosetta. This includes the D-206 rows and the D-208 rows |
| h2 without `alloc` | `kamotsu check` on copies (compiler fix 4) | frozen: three `E0701`; this build: passes |

Two kamotsu test targets cannot compile from the committed tree alone, with or without this
lane: `crc_loop` and `utf8_words` read sources with `include_str!` from `libraries/norito`
and `libraries/simdutf8`, which `libraries/checkout.py` checks out and git does not track.
They ran with the pinned trees, as the table says. The compiler built and installed in
`target/services-0.2` is `kamotsu` sha256 `55fc8b1d30f31fbcc755f0093a99f5a11e1592aae4309e957008eda9e4cf7cb8`
and `makotoc` sha256 `50f922dfa797111a638e7b030673458ce2c4c1ff41848c42553e901f711cde76`. Not run:
`scripts/windows-crypto/check-tls.py` and the other Windows checks (no Windows host or
Windows toolchain here, so the `recipe/windows/net.h` change of D-208 was not even
compiled), and the Linux paths of D-206 (`openat2`, `prctl`, `setrlimit`): `run.sh`
compiles `host_io.c` and `host_net.c` against Linux headers for arm64 and x86-64, but only a
Linux host can run them.

### Final round (round 12, 13:46–14:39), installed in `target/services-build/bin-r12`

Sources: every file `sync.sh` lists, i.e. D-206 to D-215 and compiler fixes 1 to 7. The
binaries are kamotsu sha256
`9ee72f3e2ce14d2063c841b14122eb4b97239ad18633a93c62fed842a75c819a` and makotoc sha256
`6914612117446d38f382cd0ea7a5ecf4295905fa7cef1f0f8544df0a39f3c854`. The directory is
read-only. No lane uses it, so it waits for the owner. Round 11 (`bin-r11`) was stopped
because `os_signal_wait`'s clause was outside the H2 shape (U0008); r12 differs from r11
only in that clause in `std/intrinsics.spec.mkt`.

| What | Command | Result |
| --- | --- | --- |
| build | as above | passes |
| C runtime and host contracts | `run.sh` | 34 runs pass. These include the D-214 unix rows and the D-215 signal rows in plain, ASan with UBSan, and TSan, each in thread and task modes; the task runs add two waiters and cancellation. Linux arm64 and x86-64 compile |
| unit tests of the touched crates | `--lib --no-fail-fast` for core, front, cgen, interp, validate | 443 passed, 0 failed, 1 ignored |
| syntax, core, validate; front `lowering`; cgen `type_names`, `fixed_names`; ukehi `--lib` | | 253, 26, 120 passed |
| kamotsu | as above, plus `--test carried_std` | 963 passed, 142 ignored, 4 failed. Three are the usual failures that need `libraries/norito` (`norito`, two `s2_22`). The fourth, `binary_input::interpreter_streams_binary_bytes`, is a 20 s timeout: its `kamotsu run` uses the shared `~/.cache/kamotsu` (2.0 GB), and the same binary passes alone and with a private cache. `carried_std` 2, `signal_wait_reports_only_the_three_stop_signals` and `the_interpreter_refuses_the_host_additions` pass |
| ignored host tests | `--test host -- --ignored` | 14 passed; 1 failed (blst, as above). Passing tests include `stop_signals_reach_a_waiting_program_by_pid` (debug and release; TERM, TERM then INT, INT, QUIT sent with `kill`) and `services_host_additions_run_natively_on_real_files`, which now also does a `--release` build |
| tests that need libraries | pinned trees, as above | 19 passed, including `s2_22_the_01_suite_keeps_its_core_digests` |
| release link (fix 7) | `repro/c0713`: the smallest `os_open` program, `build --release --unreviewed` | frozen, bin-s128, bin-d207, bin-r11 and bin-r12: exit 0 and the program runs. services-0.2, bin-r9 and bin-r10: C0713 `_fstatat` |
| D-215 negative control | contract suite against a runtime whose handler reports SIGQUIT as SIGINT | exit 134 at the QUIT row, as it must |
| D-207 negative control | `carried_std.rs` on d5d61bd without the fix | both tests fail with the three `String` E0701s; with the fix, 2 pass and the binaries equal bin-d207 |

### Final round (round 9, 12:01–12:15), installed in `target/services-build/bin-r9`

Sources: every file `sync.sh` lists (D-206 to D-213, compiler fixes 1 to 6). The binaries
are kamotsu sha256 `977d2b25719b26c02824a37896440a91f8f427e9f61292e9218232ad56901bac` and
makotoc sha256 `292bc47359ac85e4b0268fac2725000a6fd2cccff8b249361f569fb63fba0d1f`. They
wait for the owner. `target/services-0.2` keeps the 10:32 build, because lanes are not
switched to a new compiler.

| What | Command | Result |
| --- | --- | --- |
| build | as above | passes |
| C runtime and host contracts | `run.sh` | 34 runs pass, including the D-209 to D-211 TLS rows and the D-213 `TCP_NODELAY` rows |
| unit tests of the touched crates | `--lib --no-fail-fast` for core, front, cgen, interp, validate | 443 passed, 0 failed, 1 ignored |
| syntax, core, validate (all targets); front `lowering`; cgen `type_names`; ukehi `--lib` | | 253, 24, 120 passed |
| kamotsu | as above | 960 passed, 141 ignored, 3 failed (the same three `norito` failures) |
| ignored host tests | `--test host -- --ignored` | 13 passed, including `a_function_that_clears_registers_builds_and_runs`; 1 failed (blst, as above) |
| tests that need libraries | pinned trees, as above | 19 passed |
| fixed C names | `cargo test -p makoto-cgen --test fixed_names` | 2 passed: 253 fixed names, 29 families, none reachable |
| `TCP_NODELAY` negative control | the host-contract suite (scratch run, same runtime sources) against a runtime copy whose `mk_os_tcp_nodelay` always writes 0 | fails at the nodelay row, as it must |
| `#[clear_registers]` on p256 | copies of `libraries/p256`, unchanged and with the attribute on its five entry points: check, conformance against OpenSSL, `ct_check.py` shapes, `stack_residue.py`, `bench.py` | both copies: 2622 obligations, 2404 of 2404 agree, every `ct_check` shape passes. Secret words left in registers (release / no scrub / no scrub or wipe): 6 / 10 / 10 unchanged, 0 / 0 / 0 with the attribute. Speed is within noise. The unchanged copy's own `ct_check --self-test` fails two mutations with the frozen compiler too, because the p256 lane was editing it |
| file metadata on an open descriptor | `target/services-build/repro/fsmeta` with the 10:32 build: a proved reader (34 obligations) on a throwaway directory (private file, mode 0644, symbolic link, directory, hard link, empty file, FIFO, oversized file, mode 0640, missing file) | owner-only files are read and report their link count; the others are refused with `-EACCES`, `-ELOOP`, `-EINVAL`, `-EFBIG` or `-ENOENT` (exact values in the lane notes) |
| fix-only build against the frozen compiler | `repro/identity/run.sh`, `ctl.sh`, `wit.sh`, `lock.sh` | see compiler fix 6 |

