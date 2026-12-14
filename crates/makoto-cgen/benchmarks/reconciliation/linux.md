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
