# Checking coverage of every provider use

[`complete::check`](src/complete.spec.mkt) requires a nonempty
bank covering every outstanding use in an authenticated projection.
It supports shared providers. It takes the same typed inputs as
[`attest::assess`](../README.md) plus the independently expected
numbers of providers and uses.

**The [pinned XNU projection](../../../../../README.md) remains
open.** It has 1,635 groups and 3,715 uses. Neither a signed provider
packet nor a trusted verification key for that build was available.
The benchmark tests a synthetic inventory at those dimensions.
It says nothing about the behavior, stack consumption or available
space of an actual kernel. See the [evidence review](../evidence.md)
for the public sources checked and the pinned inventory result.

## Example

```makoto
let ok = complete::check(
    &key, &proof_bytes, &packet, &scope, epoch, &ports, &keys,
    &pick, &entries, &labels, &terms, known, room, &bank,
    &code, &depth, &mut work, true, 1635, 3715,
);
```

Use [the benchmark manifest](bench/Kamotsu.toml) for dependencies
and [`fixture`](bench/src/main.mkt) for a complete two-use example.
Use one work index per port. `true` selects indexed lookup. Take
the expected counts from the independent requirement pass on the
same projection. Uses supplied by earlier closure labels are outside
these counts. The implementation rejects mismatched sizes before
checking the packet. A false result leaves no usable certificate.

The [authentication contract](../README.md#trust-boundary) applies.
Pin the authorization key, build and projection digests, scope,
and generation independently. Check the upstream inventory,
caller domains, known charges, incoming bounds and live capacity.
The signer must stand behind the faithful coverage of each provider
and all downstream effects under those assumptions. A signature
cannot by itself establish that correspondence. Host authentication
and key management remain trusted. The fixtures' public test bytes
have no authority outside the examples.

## What the proofs establish

1. The checker requires a successful packet assessment, zero
   uncovered groups and zero uncovered uses. Counts must match both
   expected totals. It accepts one receipt per expected group.
2. The [`admitted` proof](src/complete.proof.mkt) shows that any
   missing representative would make the open-use count positive.
   Each unpaid port therefore has a particular checked receipt.
   The proof applies the credit, retained depth and return
   restrictions to the individual caller, including aliases.
3. The public postcondition gives `protected` for every such port.
   Its receipt is linked to the caller key, sealed under the step
   semantics and applicable at the incoming upper bound. The
   `execute` lemma combines the provider prefix theorem with that
   caller bound. At any smaller nonnegative incoming depth, the
   pre-step and post-step displacements remain nonnegative, both
   stack charges fit the given room and a return restores local
   depth to zero. This covers arbitrary finite prefixes, including
   repeated visits to a cycle. It does not assert termination.

4. The public contract also retains the [packet layout](../src/attest.spec.mkt).
   It relates every encoded site, payment, incoming state, label,
   receipt, instruction and depth to its corresponding typed row.
   It checks exact lengths and the 64-byte scope. The fast input
   check rejects missing or incompatible key and proof lengths,
   inconsistent table lengths and invalid room limits before
   authentication. The `format` predicate only characterizes sizes.
   Acceptance still depends on the host verification operation.

The quantification over all ports and execution prefixes is erased.
There is no second runtime walk through the histories. For partial
banks use `attest::assess` and inspect the counts individually.

## Tests and native benchmark

The [driver](bench/src/main.mkt) uses a deterministic synthetic key.
It accepts two aliases of a shared provider with both schedules.
It rejects an uncovered caller, a correctly authenticated program
that exceeds its credit, an altered projection identity and a wrong
expected number of uses. It also rejects a substituted cheaper
step, a substituted incoming caller state and a changed proof byte.
A separate scale test builds 3,715 ports with 1,635 distinct groups.
It checks for rejection with a missing key and with a missing proof
before timing the valid 398,464-byte packet using
the native authenticated-encryption operation. Each verification
authenticates the entire packet, compares every encoded field and
checks all charges. Setup and sealing are outside the timed region.
Dynamic buffers use the heap.

Each launch prints six rows. Columns give pair index, scan and
indexed repetitions, then elapsed milliseconds for scan and indexed
batches. The order alternates each pair. Every verification must
succeed. Exit 1 indicates a failed positive control, 2 a failed
negative control, 3 insufficient storage and 4 a failed scale test.

Nine launches with a 512 KiB process stack on the shared M2 Ultra
passed the controls and all 54 timing pairs. A separate checked
build produced the same executable byte for byte. Each pair verified
the packet eight times by scanning and 32 times using the index.
The median batch times were 14 ms and 27 ms respectively, or
1,750 µs per scan and 843.75 µs per indexed verification. Individual
batches ranged from 5 to 229 ms for scanning and 7 to 251 ms for
indexing. Heavy host contention makes these figures illustrative.
They measure the synthetic offline checker only.

## Proof and test coverage

All 4,588 library and 4,654 driver source obligations replayed
under `makoto-linear/4` with no cache hits. All 138 portable cases
agreed across the interpreter, checked native, ASan and TSan.
The interpreter covered 12/25 library
lines. The driver runs in native `main` so its interpreter line
count is 0/185. The authenticated operations run separately in the
native executable. The proof checker left an obligation open for
each of two isolated mutations. One accepted a missing key and
proof as a supported format. The other shifted the claimed offset
of every encoded instruction by eight bytes.

## Reproduce

At the repository root, use the pinned Makoto 0.2 tools. The
authenticated controls run in the native executable. The interpreter
does not implement the host authentication operations. On this
macOS toolchain `build --release --native-proofs --unreviewed`
replayed all 4,654 source goals and refused publication with
K0102. Services releases require a runtime grant and a supported
native recipe for every host operation. Use the checked native
build below.
It retains runtime checks. There is no independently verified
release Ofuda for this benchmark.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan" KAMOTSU_JOBS=3
src=examples/learn-stack-diagnostics/calls
rel=remaining/contracts/partial/auth
for part in . strict downstream closure remaining remaining/contracts remaining/contracts/partial "$rel" "$rel/closed" "$rel/closed/bench"
do
    mkdir -p "$out/$part"
    cp -R "$src/$part/src" "$src/$part/Kamotsu.toml" "$out/$part/"
done
a="$out/$rel/closed"
b="$a/bench"
for pkg in "$a" "$b"
do
    kamotsu --package "$pkg" fmt --check
    kamotsu --package "$pkg" test --native --sanitize --coverage-report "$pkg/lines.info" > "$pkg/test.log" 2>&1 || { cat "$pkg/test.log"; exit 1; }
    cat "$pkg/test.log"
    if grep -q 'result differs' "$pkg/test.log"; then exit 1; fi
done
kamotsu --package "$b" build
bin="$b/target/debug/completebench"
mkdir "$a/repeat"
cp -R "$b/src" "$b/Kamotsu.toml" "$a/repeat/"
kamotsu --package "$a/repeat" build
cmp "$bin" "$a/repeat/target/debug/completebench"
for trial in 1 2 3 4 5 6 7 8 9
do
    (ulimit -s 512 && "$bin") > "$out/time$trial"
    cat "$out/time$trial"
done
```
