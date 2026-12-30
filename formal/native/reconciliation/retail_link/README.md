# Comparing the retail caller

From the repository root, run the portable regression with

```sh
d=formal/native/reconciliation
sh "$d/retail_link/test.sh"
```

To run both machines, use the trusted executable built from
[the pinned Sail sources](../grouped-arm64.md#reproduction), the Unicorn
SDK directory containing `include/unicorn` and `lib/libunicorn.a`, and
the measured chain image. The SDK shipped with Unicorn 2.1.4 was used
for the comparison. The script compiles an adapter against this SDK.
Run it on a little-endian host with a C compiler and POSIX named pipes.

```sh
sh "$d/retail_link/run.sh" "$steps" "$sdk" "$chain" >mixed.json
sh "$d/retail_link/run.sh" --unicorn "$sdk" "$chain" >retail.json
```

The launcher snapshots the image and uses [vector_checks](../vector_checks)
to check its identity. [vector_trials](../vector_trials) produces the eight
columns and 17 ledger prefixes. The two inputs are passed to
[the Makoto driver](src/frames.mkt), which also checks the complete seed
digest. The variables `KAMOTSU`, `VECTOR_CHECKS`, `VECTOR_TRIALS` and
`RETAIL_LINK` select trusted local executables. With only Kamotsu installed,
the packages are built in temporary directories. For Unicorn-only replay
the optional executables `IMAGE_TOOL` and `TIMED_CLOSURE` provide the
Mach-O reader and the independent grouped frame checker. The launcher
runs both on the private image snapshot and checks the 1,088-byte depth.

## Scope

The driver sends a request for each of 17 caller stops to both engines.
Between stops it asks Unicorn alone to execute the linked batch, including
the scalar fallback. It checks the returned count, status, ledger and
caller frame and sends the entire private stack and register file back
to Sail. Each request gives the start, stop, step bound, installation
and observation ranges. Each memory block is at most one MiB. The
[adapter](unicorn.c) handles transport and the Unicorn C API. It clears
translated blocks before each run as the entry and return exchange roles.

The [scalar batch driver](../vector_trials/README.md#scalar-batch-execution)
uses the same adapter with `--stores`. Its reply appends a u64 count
followed by one address and width pair per store, in order. A new mapping
table starts a fresh emulator. An empty table keeps the existing machine
state, including ledger contents, between calls.

The [state checks](src/state.mkt) compare PC, NZCV, SP, x0 through x30
and both halves of every vector. Reports hash the little-endian 16-byte
register values in lexical name order, independently of the bridge
order. All caller stops compare code, capture, header, result and stack.
The final stop also compares all 50 million column bytes. Snapshots
cannot rule out a redundant write or establish ordering or atomicity.

In `--unicorn` mode [the standalone checker](src/runs.mkt) runs the
whole program in each of three fresh emulator instances. It checks the
ledger and eight range descriptors at every batch entry against the
seeded prefixes. The two invalid first rows reach the resolver and the
diagnostic call, respectively, with the shared counter set initially to
zero and to its maximum. Neither external call runs. The checker also
checks both handler links and the refusal record and requires the result
buffer to remain unchanged.

## Comparison fixture

The [test caller](fixtures/caller.s) builds the real eight descriptors
at every entry. Its test batch copies known ledger words from the code
section, and the caller publishes the result in the ABI's tuple order.
To rebuild the input, save the last 1,632 bytes of `vector_trials retail`
as `prefixes` in the working directory, then assemble and extract the
text section with an AArch64 ELF toolchain.

```sh
"$trials" retail >seed
tail -c 1632 seed >prefixes
clang -target aarch64-none-elf -c "$d/retail_link/fixtures/caller.s" -o caller.o
llvm-objcopy --only-section=.text -O binary caller.o caller.bin
gzip -dc "$d/retail_link/fixtures/install.gz" | cmp - caller.bin
```

The original observer recorded 771 caller steps on the real Sail model
and Unicorn with only the image identity check replaced in a disposable
copy. The live native comparison reproduced its 5,129-byte report.
The checked-in launcher retains the production identity check. The
offline fixture combines the two captured reply streams in request order.
`calls.gz` ends before the final Sail columns, `last.gz` contains the
last Unicorn bank and objects before its columns, and `incoming.gz`
holds the first incoming state and range. The test restores both copies
of the columns from the independent scalar generator and checks the
digest of every outgoing frame and the final report. These observations
exercise the bridge and state checks. Checking the measured program
and its arithmetic requires the original chain image.

The [second caller](fixtures/refusal.s) adds a first-kind check and an
atomic counter increment to exercise both handler exits. Its code and
observations are in `program.gz` and `refusals.gz`. Its report matched
all 4,602 bytes from the independent Python observer. The paired run
used disposable inputs for image selection and layout. Production checks
the complete caller and callee bindings described in
[the layout tests](../vector_checks/fixtures/README.md).

## Periodic inputs

Use [the closure launcher](../closure_emulator.sh) with the evidence
root containing `niuepay-leading/chain/measure` and
`niuepay-collected/chain/measure`, or pass a grouped chain image.
Set `UNICORN_SDK` to the SDK directory described above.

```sh
export UNICORN_SDK="$sdk"
sh "$d/closure_emulator.sh" --evidence "$e" --mutations
sh "$d/closure_emulator.sh" --image "$chain" --mutations
sh "$d/retail_link/test.sh"
```

The first command checks both builds and compares the case reports.
Use `--build leading` or `--build collected` for a single build.
The launcher can reuse `MACHO_IMAGE`, `TIMED_CLOSURE`, `BATCH_ADAPTER`,
`VECTOR_CHECKS` and `RETAIL_LINK` from trusted local builds.
Each run uses a private image snapshot. The [link reader](src/chain_links.mkt)
checks the measured identities and the selected code bytes. The grouped
check also compares the [moved strings, tables and fixups](src/chain_constants.mkt)
to the original Rust constants.

The [fixture generator](src/periodic.mkt) computes the ledger from
counts of payments and maintenance rows in each period. It predicts
35 completed batch ledgers across four one-million-row inputs.
[Unicorn](unicorn.c) executes the linked code from the closure or thunk
and records registers, a stack window and the number of preceding stores
at selected PCs. The [checker](src/checkpoints.mkt) compares the PC paths,
descriptors, frames, exact store addresses and order, saved registers
and every ledger. It checks the published tuple on return and stops
before executing the assertion handler on refusals at rows 0, 65,535
and 999,999. The grouped run additionally observes the 256-row cursor,
private scalar suffix and five upper-word carries. Each emulator run
allows up to 6,000 checkpoints and 4,194,304 store spans. Exceeding a
bound fails the check.

### Replay fixtures

The portable test compares all 200,000,000 input bytes, both incoming
register banks and all prefix predictions by digest against the original
drivers. It replays the scalar success (`trace0.0.gz`) and grouped refusal
after a full batch (`trace1.2.gz`) and checks the grouped constants against
a synthetic image and index. With the SDK, it also runs all eight trials
and fourteen post-pin instruction edits using [a test batch](fixtures/periodic.s)
that copies recorded ledger values. The previous Python driver and the
Makoto driver produced the same 18,774-byte grouped report. Two disposable
Mach-O links with private comparison pins gave identical 3,468-byte
combined scalar reports. These checks exercise the observer and transport.
The measured images are still required to replay the original arithmetic.

To rebuild the two fixture programs, set `native` to a compiled
`retail_link` and `d` to the absolute reconciliation directory. Work in
an empty directory. The fixed closure and bridge bytes in the scalar
fixture use the caller instructions from
[the timing fixture](../timed_closure/fixtures/adaptive.json.gz) with
their branch destinations relocated to the test addresses.

```sh
gzip -dc "$d/retail_link/fixtures/periodic0.gz" >scalar
dd if=scalar of=closure bs=1 skip=$((0x3080)) count=1124 2>/dev/null
dd if=scalar of=bridge bs=1 skip=$((0x1098c)) count=308 2>/dev/null
"$native" oracle 0 >success
"$native" oracle 3 >last
: >records
for j in 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15; do
    dd if=success bs=1 skip=$((224*j+32)) count=96 2>/dev/null >>records
done
dd if=last bs=1 skip=$((224*15+32)) count=96 2>/dev/null >>records
for i in 0 1; do
    clang -target aarch64-none-elf -Wa,-defsym,GROUPED=$i \
        -c "$d/retail_link/fixtures/periodic.s" -o program.o
    llvm-objcopy --only-section=.text -O binary program.o program
    gzip -dc "$d/retail_link/fixtures/periodic$i.gz" | cmp - program
done
```
