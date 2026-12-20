# iroha_fs: durable private files over the Makoto 0.2 host operations

Port of the custody surface that Niue Pay uses from Rust `iroha_fs` (Iroha commit
`db4e1e461d8eb75c1c3254fb69379a3214be5a95`, the pin in `niue-payments/rust-sibling-pins.env`;
read with `git -C /Users/takemiyamakoto/soramitsudev/iroha show <commit>:crates/iroha_fs/...`).
Modules: `fs_custody` (pure: names, exact paths, CRC-32, journal framing and recovery) and
`fs_files` (directories, retained files, exclusive creation and publication, writer locks,
the append-only journal). Every handle is a single-field `#[linear]` struct, so every path
consumes it; every operation validates its arguments in pure code before the first host
call. Failures are negative: a host code in [-4095, -1] or a library refusal
`E_INVALID -5001`, `E_UNSAFE -5002`, `E_CHANGED -5003`, `E_TOO_LARGE -5004`, `E_SHORT -5005`,
`E_VISIBLE -5006`, `E_TORN -5007`.

Status (2026-12-18): `check` passes with nothing open (91 functions, 925 obligations,
86 examples); `test --native` passes (89 tests and examples in the interpreter; the 27 that
take no linear handle agree natively, the 62 that do are skipped natively, K0506); the
native conformance run passes (§5). Plain directory, untracked.

## 1. Where Niue Pay uses iroha_fs, and what each caller relies on

| Caller | Calls | Guarantees relied on |
|---|---|---|
| `niue-core/src/kagemusha_issuer/custody.rs` `capture`, `capture_signing_key`, `pinned` (lines 100-230) | `PrivateDirectory::open_exact` (key directory), `PrivateDirectory::open` (manifest parent, originals directory), `open_retained_private`, `revalidate`, `metadata().len()`, `iroha_fs::read_exact_at`, `iroha_fs::read_at` (one byte past the length must read 0) | ancestors and directory owner-private, no symlink anywhere, regular file, one link, owner = euid, mode exactly 0400 or 0600 (and no macOS ACL), size in (0, max] (max 128 KiB manifest, 1 KiB scope pins, `ISSUER_PRIVATE_KEY_MAX_BYTES`), stable identity across the read, retained fds revalidated (named re-open, all metadata unchanged) before every signing |
| `niue-core/src/kagemusha_time_anchor/custody.rs` `capture` (lines 40-140) and `kagemusha_time_anchor.rs` | same capture pattern; `RetainedFile` custody revalidated before use | as above |
| `niue-core/src/native_browser_allocation.rs` (lines 50-100) | `RetainedFile::open_private(path)`, `snapshot()` before and after, `read_exact_at` + `read_at` EOF check, `revalidate` | as above, plus `FileSnapshot` equality (dev, ino, mode, uid, gid, nlink, len, mtime, ctime) before and after the digest is computed; the caller requires a sealed (0400) original |
| `niue-core/src/kagemusha_issuer.rs` `PrivateUnixAdapterV1` (lines 1340-1400) | `PrivateDirectory::open(parent)` held for the socket's lifetime, `revalidate`, `symlink_metadata` identity of the socket | private socket parent that cannot be swapped; socket identity (dev, ino) stable |
| `niue-core/src/bin/kotodama_deploy.rs` `reserve_preparation` (lines 425-450) | `PrivateDirectory::open_exact(parent)`, `create_retained_private("prepare-<scope>.json", 4096)`, `write_all`, `seal_read_only()`, `revalidate()` | exclusive creation (a second preparation is refused forever), byte ceiling, file and directory fsync before any signer access, sealed 0400, a crash at any step leaves the claim in place |
| `niue-core/src/bin/kotodama_deploy.rs` `original_client` | `iroha_fs::read_private(path, 65536)` | one bounded stable read of an owner-private regular single-link file through a private ancestry |
| `niue-core/src/bin/kotodama_deploy.rs` deploy journal (through `iroha_contract_deploy::journal`) | journal directory with `lock` (0600, `flock` try-lock, exact 0600 re-checked by re-open), write-once `plan.json`, `attempt-NNNN.json`, `applied-NNNN.json`, `failed-NNNN.json`, `cancelled.json`, receipt, each published by `write_atomic` CreateNew (staging `.iroha-fs-<pid>-<n>.tmp` 0600, fsync, `renameat` NOREPLACE, directory fsync); names 1..80 of `[a-z0-9.-]`; at most 128 MiB per record and 1024 entries | exclusive writer, never-overwrite publication, durability of each record before the next step, crash leaves either the old directory state or the new record |
| `niue-deploy/native-tools/src/bin/compose-enrollment.rs` (lines 140-210, 380-430) | `open_exact`, `open_retained_read_only(name, max)` (sealed 0400 inputs), `snapshot`, `len`, read, recheck; `publish()`: `create_retained_private("<name>.partial", len)`, `write_all`, `seal_read_only`, `publish_new_name(name)`, `revalidate`, `parent.sync()`; `create_child` | sealed inputs; outputs published under a fresh name only after file and directory sync; a crash leaves at most the `.partial` claim |

Not users of `iroha_fs` (they use std with the same rules by hand): `niue-fi-core/backend/staging-tools`
(`provision_fi_directory` journal: a 0700 directory of write-once 0400 records
`operation.json`, `dispatch.sha256`, `receipt.json`, created `create_new` + `O_NOFOLLOW`,
`sync_all`, parent sync; readers require regular, owner, nlink 1, `mode & 077 == 0`, length
bound, unchanged length and times across the read) and `fi_admin_lifecycle.rs` (local
`read_private`). No caller in niue-payments uses an append-only, length-prefixed log: every
on-disk journal is a directory of write-once records (see §4 for the format this package adds).

## 2. Surface and the host operation behind each guarantee

Host operations are those of kotowari 01 §6.4, implemented in
`crates/makoto-cgen/src/host_io.c` (identical at `d5d61bd`). Line numbers below refer to it.

| API | Rust counterpart | Guarantee | Provided by |
|---|---|---|---|
| `fs_custody::valid_name`, `valid_exact_path`, `join_path` | `checked_name`, `absolute`, `open_exact` spelling | one portable component; exact absolute spelling, no `.`/`..`/empty/trailing components, at most 128 components and 1023 bytes | pure code (proved: a valid name has no `/`, no NUL, is not `.`/`..`; a valid path starts with `/` and has no NUL) |
| `open_dir(path)` | `PrivateDirectory::open_exact` | the path is a directory; no symlink in any component at the time of the walk | `os_open` mode 2 (`O_RDONLY|O_DIRECTORY|O_NOFOLLOW`, line 318) on every prefix, then on the whole path |
| `create_dir(parent, name)` | `PrivateDirectory::create_child` | new 0700 child, never an existing name; parent and child synced | `os_mkdir` (`mkdir(.., 0700)`, line 356; fails on an existing name), `os_sync` on both directory handles |
| `sync_dir`, `revalidate_dir`, `next_entry`, `close_dir` | `sync`, `revalidate`, directory listing | fsync of the directory; the path still resolves without links; portable entry names only | `os_sync` (`fsync`, line 399), `os_open` mode 2 walk, `os_dir_next` (skips `.`/`..`), `os_close` |
| `open_retained(dir, name, max)` | `open_retained_private` | regular file, owner = euid, no group/other bits, no final symlink, one link, size <= max, the held handle and a second named open agree on device, inode, links, size, mtime, ctime | `os_open` mode 4 (lines 312, 329-330), `os_file_snapshot` (lines 523-548) on the held handle and on a fresh named open |
| `revalidate(f)` | `RetainedFile::revalidate` | ancestry still link-free; held handle and a fresh named open both carry exactly the retained snapshot | `os_open` mode 2 walk, `os_file_snapshot`, `os_open` mode 4 |
| `read_at`, `read_exact_at` | `iroha_fs::read_at`, `read_exact_at` | positioned reads; early EOF refused (`E_SHORT`) | `os_read_at` (`pread`, line 395) |
| `read_whole(f, out)`, `read_private(dir, name, out, max)`, `read_private_path(path, out, max)` | `bounded_read`, `read_private` | custody checked before and after, exactly the retained size read, one byte past it must be EOF, bound and buffer respected | the above |
| `create_pending(dir, name, max)` | `create_retained_private` | exclusive creation (never an existing name or a link), 0600, empty, single link, owner-only under a named open, file and directory synced before return | `os_open` mode 5 (`O_RDWR|O_CREAT|O_EXCL|O_NOFOLLOW`, 0600; lines 317, 321), snapshot, mode 4 re-open, `os_sync` x2 |
| `write_all(p, bytes) -> Pending` | `write_all` | byte ceiling enforced before writing; the writer is passed by value and returned only on success, so after any failure it is closed and consumed and can never be sealed or published | `os_write` |
| `seal(p)` | `seal_read_only` (minus the mode change, see G6) | file synced, size equals bytes written, one link, named custody, directory synced (through the directory handle the writer was created in), metadata frozen | `os_sync`, `os_file_snapshot`, mode 4 re-open, `os_sync(dir)` |
| `publish(f, name)` | `publish_new_name` | `name` is a sibling of the staging name (same directory, built from the file's own path); never replaces an existing name; the staging name is removed; directory synced; the held object (same device, inode, size, mtime; one link) is what `name` opens | `os_link` (`link`, line 356, fails with EEXIST), `os_unlink`, `os_sync(dir)`, snapshot + mode 4 re-open |
| `reconcile_publication(dir, stage, name)` | (crash recovery of the link fallback) | completes an interrupted publication only when both names are the same object with two links | mode 4 opens, `os_file_snapshot`, `os_unlink`, `os_sync(dir)` |
| `remove_private`, `write_new`, `abandon` | `write_atomic` (CreateNew) | single-link private removal; the whole create-write-seal-publish sequence, with both names checked before anything is created and the staging file removed again after a failure before publication (not after `E_VISIBLE`) | as above |
| `lock(dir, name)`, `unlock` | journal `lock` (`File::try_lock`) | exclusive nonblocking `flock`, interoperable with Rust `File::try_lock`; lock file regular, private, single link | `os_open` mode 3 (`O_RDWR|O_CREAT|O_NOFOLLOW`, `flock(LOCK_EX|LOCK_NB)`, line 331), mode 4 re-open |
| `journal_create`, `journal_append`, `journal_recover`, `journal_continue`, `segment_follows` | (new, §4) | exclusive segment creation, every record synced before it is acknowledged, recovery stops at the first torn record and syncs what it observed | `os_open` mode 1, `os_write`, `os_sync`, `read_whole` |

Proved by the checker (besides memory and arithmetic safety of every function): every
failure is in the declared error set; `next_entry`, `read_at`, `read_whole`,
`read_private*` return at most the buffer length; `reconcile_publication` returns 0, 1 or
2; `join_path` never exceeds the buffer or 1023 bytes and leaves it unchanged on refusal;
`put_record_header` and `put_journal_header` refuse exactly the oversized or short cases and
leave the buffer unchanged then; `scan_record` returns 0 or an end within the buffer past the
8-byte header; `recover_records` returns a valid end within `[start, end]`;
`read_journal_header` returns all-zero fields whenever the header is invalid.

## 3. Guarantees the host runtime cannot give today

Each is a missing operation or check in `crates/makoto-cgen/src/host_io.c` (lines at
`d5d61bd`). None is papered over: the corresponding Rust check is simply absent here, and
the conformance run reports G1 as a known gap.

- **G1 directory owner and mode.** Rust requires every ancestor to be root- or euid-owned and
  not group/other-writable (unless root-owned and sticky), and the final directory to be
  owned by euid with mode exactly 0700 (plus no macOS ACL). Mode 2 of `open_run`
  (lines 310-334) runs no ownership or mode check (the checks at lines 329-330 skip
  `mode == 2`), and `mk_os_file_snapshot` refuses non-regular files (line 534) and directory
  handles (`MK_KIND(MK_FILE)`, line 526). A group-writable or foreign-owned directory opens.
- **G2 race-free ancestry.** Rust walks from `/` with `openat(parent, component,
  O_DIRECTORY|O_NOFOLLOW)` and re-validates by name relative to held parent descriptors.
  All host path operations take absolute paths (`open_run` line 321, `path_run` lines
  354-358): `O_NOFOLLOW` covers only the final component, intermediate symlinks are
  followed, and there is no `*at` form. This package re-opens every prefix with mode 2, which
  refuses a link in any component at the time of the walk, but a concurrent swap between two
  opens is not excluded.
- **G3 directory identity.** No (device, inode) for a directory handle (same lines as G1),
  so `revalidate_dir` and `revalidate` can only re-walk the path; they cannot prove that the
  held directory is still the one the path names.
- **G4 file owner, group and mode in snapshots.** `mk_os_file_snapshot` (lines 523-548)
  returns device, inode, links, size, mtime and ctime only. Rust's `FileSnapshot` and
  `unchanged` also compare mode, uid and gid; here a change of those is caught only through
  ctime and the owner/`077` test of mode 4 at re-open.
- **G5 exact file mode.** Mode 4 tests `st_uid == geteuid()` and `(st_mode & 0077) == 0`
  (line 330). Rust admits exactly 0400 or 0600 (journals exactly 0600, sealed files exactly
  0400) and checks macOS ACLs; here 0700 or 0500 is admitted and ACLs are not examined.
- **G6 changing a mode (`fchmod`).** Files are created with `open(.., 0600)` (line 321)
  under the process umask and no operation changes a mode afterwards. So `seal` cannot make
  a file 0400 (Rust `seal_read_only`), and a restrictive umask (e.g. 0277) yields 0400 at
  creation. Readers that demand exactly 0400 (Rust `open_retained_read_only`,
  `native_browser_allocation`, `provision_fi_directory` immutable records) refuse files
  written by this package; readers accepting 0400 or 0600 (`read_private`,
  `open_retained_private`, the deploy journal) accept them.
- **G7 durable fsync on Apple.** `io_run` uses plain `fsync` (line 399). Rust's `sync_all`
  uses `F_FULLFSYNC` on Apple and `iroha_fs` uses `F_BARRIERFSYNC`/`F_FULLFSYNC`. On macOS
  `fsync` does not flush the drive cache, so "synced" here means durable against a process
  crash and an OS crash on most hardware, not against power loss.
- **G8 atomic no-replace rename.** There is no `rename`/`renameat2(RENAME_NOREPLACE)`/
  `renamex_np(RENAME_EXCL)`. Publication is `link` + `unlink` (lines 354-358): between them
  the file has two names and `nlink == 2`, which single-link readers (Rust and this package)
  refuse until `reconcile_publication` removes the staging name. Rust uses `renameat`
  NOREPLACE where available and falls back to the same link+unlink.
- **G9 reopening an existing file for writing.** Modes 1 and 5 require `O_CREAT|O_EXCL`
  (lines 316-317), mode 0/4 are read-only, and the mode-3 lock handle is `MK_LOCK`, which
  `os_read`/`os_write`/`os_sync`/`os_file_snapshot` refuse (`MK_KIND(MK_FILE)` at lines 418,
  429, 441, 453, 526). An existing journal segment therefore cannot be appended to after a
  restart; continuation starts a successor segment (§4).
- **G10 truncation.** No `ftruncate`: a torn tail stays on disk and is skipped by recovery
  and by the successor's binding, never removed.
- **G11 lock identity.** A lock handle has no snapshot (line 526 refuses `MK_LOCK`), so the
  lock file's custody is checked by a separate named open; the lock cannot be tied to the
  inode that was checked.
- **G12 non-regular files.** `open_run` refuses non-regular files for modes other than 2
  (line 329) and snapshots refuse them (line 534): the socket identity check of
  `PrivateUnixAdapterV1` (dev, ino of a Unix socket) cannot be expressed.

A host-runtime addition that closes G1-G4 and G11 needs: `openat`-relative opens with
`O_NOFOLLOW` per component, an `fstat` view of directory and lock handles including mode,
uid and gid; G5/G6 need `fchmod` and the full mode; G7 needs `F_FULLFSYNC` (or
`F_BARRIERFSYNC`) on Apple; G8 needs a no-replace rename; G9/G10 need an append open of an
existing regular file and `ftruncate`.

## 4. On-disk formats

Published files and lock files have no framing: bytes as written, mode 0600 (G6).

**Journal segment (new format; no Niue tool writes an append-only log).** A segment is one
file created exclusively. Header, 32 bytes, little-endian:

| offset | bytes | field |
|---|---|---|
| 0 | 8 | magic `IROHAFSJ` |
| 8 | 4 | version 1 |
| 12 | 4 | sequence number, from 1 |
| 16 | 8 | valid length of the predecessor segment (0 for sequence 1) |
| 24 | 4 | CRC-32 of the predecessor's valid prefix (0 for sequence 1) |
| 28 | 4 | CRC-32 of bytes 0..28 |

Records follow: `[len: u32 LE][crc: u32 LE][payload: len bytes]`, `len <= 16 MiB`, `crc` the
CRC-32 (ISO-HDLC, as zlib) of the four length bytes followed by the payload. Recovery reads
records until the first one that is short, oversized or fails its CRC; nothing after it is
interpreted. A zero-filled tail is torn (the CRC of four zero bytes is `0x2144df1c`). After a
crash the writer cannot reopen the segment (G9) or cut the tail (G10): `journal_continue`
creates segment `n + 1` whose header binds the predecessor's valid length and CRC, and
`segment_follows` checks that binding, so a reader of the chain stops each segment at the
bound length. `journal_recover` syncs the segment it read before returning, so the prefix it
reports is durable before a successor is built on it. Each `journal_append` writes the
record and fsyncs it before returning; after any failure the handle refuses further appends
(`E_TORN`).

Crash behaviour at each step:

| step | after a crash at this point |
|---|---|
| `create_pending` before the sync | an empty or unsynced private file under the staging name; `reconcile_publication` reports 1; remove it |
| `write_all` | the staging file holds a prefix; never published (on an error the writer is consumed and `write_new` removes the staging name; a crash never reaches `publish`) |
| `seal` | as above |
| `publish` between `link` and `unlink` | both names, same object, two links: readers refuse; `reconcile_publication` returns 2 after removing the staging name |
| `publish` after `unlink`, before the directory sync | the new name may or may not survive an OS crash (never a partial file); after a process crash it is present |
| `journal_create` | no file, an empty file or a partial header: recovery reports no header and no records |
| `journal_append` mid-record | recovery stops before the torn record; every record acknowledged earlier survives |

## 5. Verification

Commands (frozen compiler `K=/Users/takemiyamakoto/soramitsudev/makoto/target/head-d5d61bd/kamotsu`):

    $K --package libraries/iroha_fs check
    $K --package libraries/iroha_fs test --native
    /opt/homebrew/bin/python3.12 -B libraries/iroha_fs/conformance/compare.py --kamotsu $K

The interpreter refuses `fs` (K0507), so every example of an `fs` function takes a pure
refusal path (handle 0, invalid name or path) before any host call; examples that take a
linear handle are skipped natively (K0506, "cannot manufacture a linear resource"). The
behaviour is tested natively by `conformance/compare.py` with the checked driver in
`conformance/src/main.mkt`, in a fresh private directory under `$TMPDIR`: round trips at
sizes 0 to 1 MiB, refusal of symbolic links (final component and ancestor), group- and
other-accessible files, second hard links, FIFOs, directories, pre-existing destinations and
staging names, oversize reads, non-portable names and inexact paths; writer-lock exclusion;
recovery of the journal truncated at every byte offset (header and last record), with every
byte of the last record corrupted, and with zero-filled tails; a continuation segment; and
crash injection (SIGKILL at random points) of journal writers and of a publication loop with
a concurrent reader.

Last run (2026-12-18, macOS arm64, `--no-build` after `$K --package
libraries/iroha_fs/conformance build`): `all 5211 checks passed (counters and known gaps
excluded)`, exit 0, 2 min 57 s. Main counts:

- round trips: 7 sizes; each published file is a single-link regular 0600 file, both readers
  return the bytes, and the staging name is gone;
- refusals: every case above refused with the expected code; refused publication leaves the
  old destination bytes and no staging name; a symbolic link used as a staging name is never
  followed. A symbolic link as the final directory component fails with `-ENOTDIR` on macOS
  (`O_DIRECTORY|O_NOFOLLOW`), `-ELOOP` on Linux; both are accepted;
- torn journal: 257 truncation offsets, 225 equal to the reference reader's result, 32 torn
  headers (no header, no records), 45 torn last records and 45 corrupted last records (the
  four earlier records survive), 5 zero-filled tails ignored;
- crash injection: 40 killed journal writers (36302 records recovered; every acknowledged
  record survives, at most one unacknowledged record, recovered records equal the written
  ones) and 40 killed publication loops (4316 published names read the complete new bytes;
  the concurrent reader saw 294750 absent, 21278 complete and 51 two-link observations and
  never a partial file; reconcile resolves the in-flight version);
- `write_new` with a non-portable destination name refuses before creating anything (the
  run that found this left a staging file behind; it now validates both names first and
  removes its staging file after a later failure);
- known gap G1 observed as expected: a 0775 directory opens, because the host cannot report
  a directory's mode.

Checker notes found while writing this package:

- A `let` bound to an `if` expression, an `&&`/`||` chain stored in a `let`, or a nested
  `Ok(Some(x))` pattern made later return obligations fail with "unsupported conditional
  expression" (K0207); rewriting them as statements proved.
- `return Err(e)` with `e` bound from another call's `Err` (and `Ok(n)` with `n` bound from
  its `Ok`) left the caller's postcondition open ("unsupported conditional expression"):
  the callee's `is_err(r) ==> fs_error(err_spec(r))` summary reaches the prover as an
  `if`-expression and the bounded search does not combine it with the `match` binding. Two
  fixes that keep the behaviour: return `Err(fail_code(e))`, where `fail_code` passes every
  failure code through unchanged and has the plain contract `fs_error(result)`, or re-check
  the bound at run time (`if n > out.len() { return Err(E_INVALID); }`, unreachable).
  Preconditions of later calls proved from such summaries without help.
- An `if a || b` (or `&&`) condition earlier in a function adds a join equation with an
  `if`-expression to every later goal; together with a callee's `Result` summary that was
  enough to leave a later postcondition open (`read_private_path`). Splitting the condition
  into one `if` per test proved.
- A private helper without `ensures` (such as `empty_path`) gives callers nothing: its body
  is not unfolded for their postconditions.
- A precondition about the length of a slice of a struct's array field
  (`last_slash(&f.bytes[0..f.len])`) was not provable ("unsupported logic function
  application"); a helper taking the struct (`last_slash_of(&f)`) proved.
- A multi-field `#[linear]` struct cannot be destructured (E0665); handles are single-field
  linear wrappers around a non-linear state struct.
- `&mut` calls must be statements or the whole right-hand side of a `let` or assignment
  (E0655), also inside `match` scrutinees and `if` conditions.
