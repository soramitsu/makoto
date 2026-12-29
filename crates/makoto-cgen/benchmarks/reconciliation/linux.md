# Reconciliation on Linux

`linux.py` cross-compiles the emitted C and both Rust references, then boots a
single-CPU Linux guest with a disposable RAM filesystem. It attaches no disk
or network device. This checks the compiled code and C ABI on the selected
target. The stage S0 Ofuda covers the sources and Core. The Linux checks
provide separate test evidence and make no speed comparison.

## Run the check

Use a [benchmark archive](README.md) from `run.py --archive` as `$INPUTS`.
The driver checks the four input digests against `manifest.json` when present.
For a historical run, save the verified release's C library output from
`makotoc emit-c --library --release` in a fresh directory as `kernel.c`. Copy
the matching `selfcheck.rs`, `oracles.rs` and `timing.rs` from the package's
`selfcheck/` to that directory. Use identical files across architectures.

The host needs Python 3, Clang, Rust with the target's musl standard library
and bundled linker, and QEMU system emulation for the chosen architecture.
Supply the target's musl include directory, Linux kernel with initramfs and
serial console support, and a static BusyBox with `sh`, `mount`, `uname` and
`poweroff`. The local runs used Debian's `musl-dev`, `busybox-static` and
versioned cloud kernel packages such as `linux-image-6.12.117+deb13-cloud-amd64`.
Use the uncompressed arm64 kernel image or the x86-64 bzImage.

From the repository root, set `arch` to `aarch64` or `x86_64` and point the
other variables at the chosen files. Supply a new output directory per run.

```sh
python3 -B crates/makoto-cgen/benchmarks/reconciliation/linux.py "$INPUTS" \
  --arch "$arch" --headers "$HEADERS" --kernel "$KERNEL" \
  --busybox "$BUSYBOX" --out "linux-$arch"
```

The default accelerator is TCG. On a matching host, add `--accel hvf` for
macOS or `--accel kvm` for Linux. The driver prints versions, commands and
SHA-256 digests. The output directory retains both executables, the shared
Clang object, copied inputs, `initramfs.cpio` and `console.log`.

On a slow emulator, `--million-only` selects just step 2 below. It builds
one executable and skips the randomized corpus and broken-oracle control.
The driver checks a distinct transcript for this mode. A focused run cannot
pass as the full suite.

## Expected results for the 844-obligation fixture

1. The fixture runs 17,867,493 checks with zero mismatches, including
   overflow, invalid batches, time predicates and 600 randomized ledgers.
2. For another million seeded retail receipts, each of 16 chunks must return
   its full accepted count and status zero. After every chunk, all seven
   totals must agree across Makoto, the Rust columns and the Rust receipt
   port. The final totals must also match independent prefix sums and the
   pinned result in `linux.py`.
3. The same C object links against a second build with the fixture's
   `broken_oracle` flag. This changes one rejection in the Rust port and one
   credit in the column reference. Its deterministic boundary run must
   report 8,208 mismatches in 6,664,493 checks and exit 1. The `MISMATCH`
   lines after `check-0` belong to this negative control.

## Local results on 2026-12-13

The archived `7f2d9dfc` tools replayed all 844 source obligations under
`makoto-linear/4` in a local unreviewed rehearsal. Regenerating the C gave
the same SHA-256 as the archive,
`34a9a68f5948c03661b89c1778b0a7f472a81cb81bdeaafa07f2bf5ec59902d4`.
Both targets used Apple Clang 21.0.0 at `-O3`, rustc 1.97.1 at
`-C opt-level=2`, QEMU 11.1.4 and Debian Linux 6.12.117.

| Guest | Accelerator | Result |
| --- | --- | --- |
| aarch64 | HVF | All three steps passed, including the expected negative control. |
| x86_64 | TCG | All three steps passed, including the expected negative control. |

All 35 lines from the unit vectors through `control-1` agreed across both
guests. The first x86-64 run hit a 20-minute timeout on a busy host. The
full retry with `--timeout 10800` completed. The driver now allows one hour
by default and saves the console during execution, including on a timeout.

## Native x86-64 measurement

The [grouped release](grouped.md) passed the full Linux checks on
aarch64 with HVF and x86-64 with TCG. The 35 result lines from both guests
agreed, including all seven totals, 17,867,493 positive checks with zero
mismatches and 8,208 detected discrepancies in the negative control.
All seven exported functions in each guest binary matched the respective
Clang object. Neither guest provided a native P4 timing result.

The [P4 builder](p4_build.py) takes the **exact x86-64 object** from that
guest run. It links it with two copies of the primary million-row harness,
one for the original Rust columns and one for the strongest `difference`
control. Both use Rust 1.97.1, optimization level 3, fat LTO and one
codegen unit. The two static PIEs and their manifest were reproduced
byte for byte in separate directories. The command for rebuilding the
pair needs the matching musl Rust target and bundled linker.

```sh
bench=crates/makoto-cgen/benchmarks/reconciliation
b=target/services-02/7f2d9dfc-grouped
python3.12 -OB "$bench/room_linux.py" --archive "$b" --grouped
python3.12 -OB "$bench/p4_build.py" --archive "$b" --check
python3.12 -OB "$bench/p4_build.py" --archive "$b" --out fresh-pair
python3.12 -OB "$bench/p4_native_tests.py" --archive "$b"
```

The [runner](p4_native.py) verifies both complete files and all seven
function bodies before execution. On a quiet physical Linux x86-64 host,
the second command below makes four single-worker runs with 120 trials
each, in original, difference, difference, original order. The first and
last commands work offline on either architecture. For the standalone kit
place `p4_native.py`, `p4_build.py`, `linux_elf.py` and `run.py` next to
the `p4` directory. Include [the checker launcher](../../../../formal/native/core_binding.py)
as `core_binding.py` and copy `Kamotsu.toml` and `src` from
[the timing package](../../../../formal/native/reconciliation/replay)
into a sibling `replay` directory. Put matching `kamotsu` and `makotoc`
on PATH for the timing checks. Use the original kit for historical runs.

```sh
python3.12 -OB p4_native.py p4 --check
python3.12 -OB p4_native.py p4 --out results > measured.json
python3.12 -OB p4_native.py p4 --replay results --require-faster > recomputed.json
```

Each run must pass the functional preflight and all totals checks.
With `--require-faster`, an elapsed median paired speedup of one or less
or at most 60 wins in any run causes exit 2. The reader checks sample
order, CPU and wall times, duplicate streams, printed values and process
status. It cannot authenticate the host or clock. The replay controls
exercise existing Apple trial files under their own identities. The
service decision still requires a genuine native timing run and
conformance results.

## Count-first Linux x86-64 measurement

Select `--count` for the count-first release on every command. The
default remains grouped. Each selection pins a distinct build manifest.
Measurement records its exact digest, and replay rejects results for the
other build.

The two count-first guest transcripts matched all 35 earlier result lines.
On x86-64, only `record_batch` changed among the seven exports. Its body
decreased from 1,652 to 1,522 bytes. Both static PIE benchmarks contain the
same seven functions as the checked x86-64 object. The ELF checks verify the
PIE marker, absence of an interpreter and absence of required shared
libraries. The original and matched Rust controls use the same harness
and build flags as the grouped release.

Use the retained validation inputs and two fresh output directories to
repeat the cross-build. The Rust compiler needs its x86-64 Linux musl
target. The offline checks use the archived object and the pinned guest
transcript. They do not execute either Linux program.

```sh
bench=crates/makoto-cgen/benchmarks/reconciliation
v=target/services-02/7f2d9dfc-validation
python3.12 -OB "$bench/room_linux.py" --archive "$v" --count
python3.12 -OB "$bench/p4_build.py" --archive "$v" --count --out count-p4
python3.12 -OB "$bench/p4_build.py" --archive "$v" --count --out repeat-p4
diff -rq count-p4 repeat-p4
python3.12 -OB "$bench/p4_build.py" --archive "$v" --count --check --out count-p4
python3.12 -OB "$bench/p4_native_tests.py" --archive "$v" --count --pair count-p4
```

The 33 negative controls include changes to each payload file and both
linked batch bodies, a swapped control with recomputed hashes, incorrect
release selection and repeated clocks. Four Apple trial files exercise
the timing parser under their own image identities.

The standalone count-first kit has the same four Python files and `p4`
directory as the grouped kit. Run the first command on either host. For
the second, use a quiet physical x86-64 Linux machine and a new results
directory. The last command rechecks the saved data offline.

```sh
python3.12 -OB p4_native.py p4 --count --check
python3.12 -OB p4_native.py p4 --count --out results > measured.json
python3.12 -OB p4_native.py p4 --count --replay results --require-faster > recomputed.json
```

The two cross-builds reproduced every file byte for byte. Native Linux
performance remains unmeasured. Neither code size nor guest timings
establish the P4 service threshold.

### Exercise the complete Linux harness under emulation

[p4_smoke.py](p4_smoke.py) boots the two count-first static executables
separately under QEMU TCG, with one virtual CPU, no disks and no network.
Each program runs its self-checks and one complete six-order rotation
of Makoto, Rust columns and Rust receipts. The reader checks 17,867,493
self-checks per binary, zero mismatches, the seven independently
recomputed totals, both clocks, the order and the exit status. It also
rejects eight altered transcripts per executable. The summary omits
speed estimates. Emulated clocks cannot establish the native P4 gate.

Use the caller audit archive for offline replay. A fresh run needs
`qemu-system-x86_64`, the pinned Debian cloud kernel
`6.12.117+deb13-cloud-amd64` and the matching static BusyBox. The
runner checks both input digests before creating the ramdisks.

```sh
bench=crates/makoto-cgen/benchmarks/reconciliation
v=target/services-02/7f2d9dfc-closure
python3.12 -OB "$bench/p4_smoke.py" "$v/p4" --replay "$v/smoke"
python3.12 -OB "$bench/p4_smoke.py" "$v/p4" --out guest-check \
  --kernel "$KERNEL" --busybox "$BUSYBOX"
```
