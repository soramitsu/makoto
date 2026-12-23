# Authenticated provider evidence

[`attest::assess`](src/attest.spec.mkt) verifies authentication on an
immutable evidence packet, checks every encoded field against the
caller’s typed inputs and runs [`provision::assess`](../README.md).
It returns the same four exact group and use counts. A valid signature
alone earns no stack credit.

**XNU status.** No authorized XNU signer, provider packet or authenticated
provider models were supplied for the [pinned projection](../../../../README.md).
The 1,635 groups and all 3,715 uses remain open. The [examples](src/attest.mkt) use synthetic
providers and test identities. The [native benchmark](bench/src/main.mkt)
uses public test keys. Never deploy those keys.

For a single decision on the entire inventory,
[`complete::check`](closed/README.md) also requires every outstanding
use to have a provider and checks independent expected totals.

The [evidence review](evidence.md) records the pinned image, the
sources checked and the remaining proof obligations.

## Trust boundary

Supply the following independently of the packet and its sender.

- `key` is the pinned authorization key for this exact scope. Its
  type follows from the key length. The input packet cannot select
  another key or verification mode.
- `scope` is 64 bytes. The first 32 bytes identify the exact image by
  digest. The last 32 bytes identify the reviewed projection including
  its semantics, caller domain, all matching entries, external effects,
  reentry and transitive work. Compare against a locally verified
  identity. Do not copy the expected identity out of an incoming message.
- `epoch` names the currently authorized generation. Its equality check
  prevents replay across generations when the caller advances this
  value. This stateless function accepts repeated presentation of the
  same authorized packet at the same generation.
- The complete input inventory, local peaks, labels and incoming bounds
  must be checked by the originating projection. Obtain available
  stack room from the deployment. The verifier binds those inputs to
  the provider evidence. It cannot establish live capacity or prove
  that a provider model completely represents a real implementation.

The [native code](src/attest.mkt) uses the existing Makoto host
intrinsics. A 1,952-byte public key selects `os_mldsa65_verify` with a
3,309-byte detached signature, context `Makoto.Stack.Providers.v1` and
the **entire** packet as its message. Only the exact success status 1
passes. A 32-byte symmetric key selects `os_chacha_open` with the entire
packet as associated data. The proof consists of a 12-byte nonce
followed by the 17-byte authenticated encryption of a single zero byte.
The verifier requires a one-byte output equal to zero. All other key
and proof lengths fail. Use a dedicated key for this purpose. A symmetric
issuer must use a fresh nonce for each encryption under its key, and
every holder of that key can also issue evidence.

The runtime implementation of the selected intrinsic is trusted. Its
source contract bounds the status and output. Native replay proves
byte binding and the downstream stack obligations conditional on
the checked inputs. It does not prove a cryptographic theorem or
the signer’s statement about the machine. The source and executable
must themselves be verified against the intended review policy.

## Usage

An authorized producer can call `attest::encode` with an exactly sized
buffer. It serializes and rechecks the packet against all supplied
fields. Only use the buffer on success. Before signing, the producer
must independently establish that these models cover every relevant
behavior in the asserted scope. Encoding alone makes no such claim.

```makoto
let encoded = attest::encode(
    &mut packet, &scope, epoch, &ports, &keys, &pick, &entries,
    &labels, &terms, known, room, &bank, &code, &depth,
);
```

The receiver uses independent expected values and a workspace with
one index per port.

```makoto
let report = attest::assess(
    &key, &proof_bytes, &packet, &scope, epoch, &ports, &keys,
    &pick, &entries, &labels, &terms, known, room,
    &bank, &code, &depth, &mut work, true,
);
```

If `report.ok` is false, ignore the counters and workspace. In
particular, an authentication failure returns an invalid report
with zeroed counts. For full coverage require `report.ok`,
`report.open == 0` and `report.groups == 0` on the original complete
table. Partial receipt sets are allowed. An authenticated but invalid
model leaves its group open. The final boolean selects a forward
merge of the sorted bank or a fresh lookup at each head.

## Packet layout

All integers occupy exactly eight bytes, unsigned big-endian. Offsets
and counts refer to the original slices, including every non-head use,
unused slot and padding step. The header contains these nine words
in order, followed by the raw 64-byte scope.

```text
0x4d4b535450563031  epoch  known  room  ports.len  entries.len  labels.len  bank.len  code.len
```

The magic word spells `MKSTPV01`. The following arrays are concatenated
in this order without gaps. Each row holds the listed words.

| Array | Bytes per row | Fields |
| --- | ---: | --- |
| Ports | 72 | owner, slot, depth, kind, key, pick, term head, keep, credit |
| Entries | 16 | live, via |
| Labels | 32 | rank, hop, port, peak |
| Receipts | 80 | head, key, owner, slot, kind, depth, need, peak, first, len |
| Code | 32 | kind, arg, bytes, depth label |

The total size is 136 bytes plus the exact array sizes. Short or
trailing data, mismatched parallel lengths, changed aliases and
out-of-order receipts are rejected. Authentication covers the
header and every array in a single operation. Packet comparison
takes linear time and constant auxiliary space, on top of the
existing assessment workspace.

## Portable controls

The three-port [`demo` fixture](src/attest.mkt) has two unpaid
callers and one already covered call. Both unpaid uses share a
provider that grows and restores 40 bytes and uses up to eight
incoming bytes. The interpreter runs this fixture through the wire
comparison and both lookup schedules.
A variant requiring a ninth incoming byte leaves both uses and
one group open. Other variants change the magic word, receipt
count, image, projection, epoch, capacity, alias, key table,
selection, term, entry, label, receipt, instruction, depth, packet
contents or packet length.

Makoto host crypto requires native execution. The [checked native driver](bench/src/main.mkt)
calls `controls` before its timing loops. It exercises the entire
authentication and assessment path on 21 cases, including an authentic
program that exceeds its credit, a wrong key, a damaged authenticator,
substitutions in the typed data, and truncated evidence. It also checks
that the runtime rejects a zero signature under an unknown ML-DSA key.
The authenticated positive fixtures exercise the symmetric path.
No matching ML-DSA signer was available. The interpreter and sanitizer
test counts exclude the native-only checks in `main`.

## Native benchmark

[`authbench`](bench/src/main.mkt) uses 512 synthetic caller records
sharing 256 heads. The bank covers no heads, the last half or all.
Odd heads require a ninth byte in alternating cases. Every round
authenticates the complete packet, checks the bindings, replays the
programs and checks the four counts and every head’s receipt index.
The clock includes one packet creation and test authenticator per batch.
The synthetic inputs are immutable per nonce and use a different
public test key from the native three-port fixture.

The fast schedule walks the sorted bank once. For H heads and B
receipts, lookup costs O(H + B) instead of up to O(H B) with the
restart schedule. Both authenticate and match every byte, so a
cheaper lookup need not improve the elapsed time on small banks.

The driver alternates order over six pairs per case. Its columns
are case, pair, restart and merge repetitions, then restart and
merge elapsed milliseconds. Normalize each elapsed time by its
own repetition count before comparing.

All 54 timing pairs passed in three checked arm64 launches with a
512 KiB stack limit. Times are separate medians in microseconds per
assessment. The paired ratio is the median of the normalized restart
time divided by merge time within each pair.

| Mode | Bank | Restart µs | Merge µs | Paired ratio | Merge wins |
| ---: | --- | ---: | ---: | ---: | ---: |
| 0 | Empty | 72.3 | 60.5 | 1.60× | 12/18 |
| 1 | Half | 60.5 | 50.8 | 1.06× | 9/18 |
| 2 | Full | 85.9 | 56.6 | 1.50× | 14/18 |

The shared host was heavily loaded. The shortest batch was 5 ms,
and the empty-bank control had a large swing with no lookup work
to eliminate. These measurements do not establish a reliable speedup.
They time the offline checker only.

## Reproduce

Run at the repository root with the pinned Makoto 0.2 tools on
`PATH`. These commands stage the complete source closure. The
portable checks do not read a system image or require any real keys.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan" KAMOTSU_JOBS=3
src=examples/learn-stack-diagnostics/calls
rel=remaining/contracts/partial/auth
for part in . strict downstream closure remaining remaining/contracts remaining/contracts/partial "$rel" "$rel/bench"
do
    mkdir -p "$out/$part"
    cp -R "$src/$part/src" "$src/$part/Kamotsu.toml" "$out/$part/"
done
a="$out/$rel"
b="$a/bench"
kamotsu --package "$a" proof-coverage --report "$out/goals.json"
for pkg in "$a" "$b"
do
    kamotsu --package "$pkg" fmt --check
    kamotsu --package "$pkg" test --native --sanitize --coverage-report "$pkg/lines.info" > "$pkg/test.log" 2>&1 || { cat "$pkg/test.log"; exit 1; }
    cat "$pkg/test.log"
    if grep -q 'result differs' "$pkg/test.log"; then exit 1; fi
done
mkdir -p "$a/repeat"
cp -R "$b/src" "$b/Kamotsu.toml" "$a/repeat/"
kamotsu --package "$b" build
kamotsu --package "$a/repeat" build
bin="$b/target/debug/authbench"
cmp "$bin" "$a/repeat/target/debug/authbench"
for run in 1 2 3
do
    (ulimit -s 512 && "$bin") > "$out/timing$run"
    cat "$out/timing$run"
done
```

In a scratch copy, dropping the port slot comparison opened one
of seven `port` obligations. Dropping the receipt’s program offset
comparison opened one of 19 `match_receipts` obligations.

## Qualification

All 4,369 library obligations and all 4,492 benchmark obligations,
including dependencies, replayed with `makoto-linear/4`. All 129 library cases and 133 driver cases
agreed across the interpreter, checked native, ASan and TSan.
Interpreter coverage reached 291/317 executable library lines and
8/224 driver lines. The native-only `main` executes the authenticated
controls and benchmark separately.

On this macOS host, `kamotsu build --release --native-proofs --unreviewed`
replayed the driver proofs and wrote a source lock before K0102.
The macOS services release recipe accepts only the embedded thread
runtime. These authentication operations require native crypto services.
No release Ofuda was issued. Ordinary `kamotsu build` selects the
checked native path with runtime safety checks retained. Two clean
checked builds produced byte-identical executables. Both passed
the source proof check. A separate release attempt with `--locked`
replayed all 4,492 source goals, preserved the source lock and
stopped at the same host-recipe limitation.
