# Grouped batch reference

The [scalar model](src/ledger.mkt) works on the eight physical row
fields. It checks conservation with a full sum, tests row shape, checks
the two counters before any amount, and computes all new values before
publishing a successful row. It uses unsigned 128-bit amounts with
overflow checks. It shares no equations with the solver or the checked
implementation.

Run `sh formal/native/reconciliation/vector_trials/test.sh` from the
repository root with a current Kamotsu. The stream digests cover the
complete inputs and answers from the previous independent Python
implementation. `hardware.json` records the symbolic and SLEIGH
observations for the request stream. To run those checks against the
live tools, use the [grouped reproduction](../grouped-arm64.md#reproduction).

## Scalar batch execution

Use a little-endian host with a C compiler, POSIX named pipes and the
Unicorn 2.1.4 SDK. Set `UNICORN_SDK` to the directory containing
`include/unicorn` and `lib/libunicorn.a`, or activate a virtual
environment with that SDK in its `unicorn` package.

```sh
d=formal/native/reconciliation
sh "$d/adaptive_emulator.sh" --evidence target/services-02 --mutations
```

The launcher builds the Mach-O reader and this package in temporary
directories unless `MACHO_IMAGE` and `VECTOR_TRIALS` select local tools.
The [driver](src/scalar.mkt) checks each body against the six
[release pins](../adaptive_release/pins.json) before sending bytes to
Unicorn. [Case generation](src/scalar_cases.mkt) and register generation
use separate MT19937 streams with seed 1925721. The emulator reports
the register bank, ledger and ordered store spans. Makoto checks all
eight statuses, the accepted prefix, preserved registers, stack pointer,
frame bounds and published totals. The three residual-credit schedules
also check the exact sequence of bytes written to the ledger and run
four chains without reinstalling the ledger between calls.

The portable test compares digests from the independent Python model
for 622 cases (18,855,776 bytes), the same cases plus 13 chained calls
(19,038,380 bytes), and 635 incoming register banks (492,760 bytes).
With `UNICORN_SDK` set, the test also runs those calls and six instruction
edits using a [synthetic loop](fixtures/scalar.s). Rebuild it with

```sh
cd formal/native/reconciliation/vector_trials/fixtures
dir=$(mktemp -d)
clang -target aarch64-none-elf -c scalar.s -o "$dir/scalar.o"
llvm-objcopy -O binary --only-section=.text "$dir/scalar.o" "$dir/scalar.bin"
gzip -nc "$dir/scalar.bin" >scalar.gz
```

During migration the Python and Makoto drivers produced identical reports
with and without all 33 edits across six disposable links with private
pins. Both rejected missing, truncated and swapped inputs. The retained
images are required to repeat the check on the measured instruction bytes.

## Whole batch execution

Use [the launcher](../vector_execution.sh) with the options in the
[reproduction guide](../grouped-arm64.md#reproduction). It snapshots the
image once, resolves two unpatched functions, checks the batch PC and
digest, and checks the scalar digest, call target and stack depth with
`timed_closure grouped-frame`. The internal `execute` command expects
the launcher to have made those checks.

Makoto sends the two bodies once and installs fresh descriptors, stack,
ledger and columns at each call. The emulator retains the unassigned
registers. A field mask selects the registers to reset. The checker
compares the return PC, preserved registers, caller stack, ledger page
and both result registers with its independent expectations. It checks
only the preserved low halves of v8 through v15.

The portable test replays 246 captured replies and checks the digest of
every request together with the report. Set `UNICORN_SDK` to the SDK
directory to repeat the observations with the C bridge. The
[fixture](fixtures/returns.s) uses x17 as a cursor across calls and
copies recorded answers through an actual BL and RET. To reconstruct
its two data files, take the final 104 bytes of each record from
`corpus` in order. Assign each distinct eight-byte word a one-byte
index in first-use order. Write the indices to `indexes` and the
distinct words to `words`. Assemble as AArch64 ELF and extract the text
section. The first 1,688 bytes start at 0x1000449d0 and the next 6,108
follow immediately. Prefix each body with its little-endian u64 PC to
obtain the contents of `fixtures/returns.gz`.

The migration also compared both CLI reports with the old driver using
a disposable linked fixture with private pins and checked 30 changed
observations. These comparisons test the bridge and the checker. The
retained images are still required to check the actual arithmetic.

## Commands and wire format

All integers use little-endian byte order. Each packed row contains a
one-byte kind, six u64 fields and a one-byte flags value. An opening
ledger has seven u128 fields. In a published ledger the two counts are
u64 values, and each wide amount is a pair of u64 words, high first.

* `reference FILE` accepts an opening ledger, eight u64 lengths and
  up to 65,536 packed rows. An oversized batch or any mismatched
  length produces status 7. The reply is a u32 accepted prefix length,
  a u32 status and 96 bytes containing the published ledger.
* `corpus`, `sail` and `extended` emit 246, 12 and 253 cases in the
  original order. Each case begins with a newline-terminated ASCII
  label, a u32 row count and a u32 mismatched column index (8 if all
  lengths match). The opening, packed rows and reference reply follow.
  The native generator checks each reply against the accepted prefix.
* `retail` generates the eight million-row columns from the xorshift64*
  seed, then 17 published ledgers. The first ledger is empty and each
  subsequent ledger includes the next slice of up to 65,535 rows.
* `requests` emits the 12 architecture queries. `check FILE` compares
  the corresponding observations with the expected answers. The
  instruction models, emulator and solver remain external.

## Sail requests and returns

[The batch driver](src/batches.mkt) emits the complete command stream
for the [C adapter](../vector_sail.c). `labels` reports the accepted
counts and status codes for the short trials. `batches CODE` runs those
12 trials. `all-batches CODE` runs the extended 253 cases. Each requires
a 7,812-byte input with the batch PC, 422 words, fallback PC and 1,527
words. The [host](../vector_sail.py) obtains these bytes from the matched
links. It forwards each length-delimited request to the adapter. The
checker reads binary replies directly from the adapter's output.

A decimal length line precedes each request. A trailing LF flushes the
request and is removed by the host. A zero length announces the final
JSON report. Each response begins with the marker, step count, PC,
33 scalar registers and 32 vector registers. The checker compares all
14 requested memory regions, including both code bodies, the caller,
stack guard, guarded ledger, eight columns and descriptors. It checks
only the preserved low halves of v8 through v15. The short run shares
a 50,000-instruction budget. Both modes cap each trial at 10,000 plus
300 instructions per input row.

The compressed fixtures contain synthetic code and responses for
testing the protocol. The batch starts with a three-instruction
zero-result stub. The expected responses use the independent trial
answers, steps 100 through 111 and altered upper vector halves. They
test framing and comparisons without claiming that the stub produces
those answers. The live check needs the paired images and model
specified in the [reproduction instructions](../grouped-arm64.md#reproduction).
