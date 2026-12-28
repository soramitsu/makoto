#!/bin/sh
# Package the generated C seed separately from the maintained Makoto sources.
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/.." && pwd)
cd "$root"
out=target/selfhost
if [ ! -r "$out/makoto-seed.c" ]; then
    echo 'Build the Makoto seed with selfhost/bootstrap.sh first.' >&2
    exit 1
fi
work=$(mktemp -d "$out/kit.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
kit=$work/makoto-seed
kernel=crates/kamotsu/src/native_proof
library=libraries/kagemusha/src
unicode=libraries/serde_urlencoded/src
flate=libraries/flate2/src
for name in ipaddr language_tags http1; do
    src=libraries/$name
    mkdir -p "$kit/$src/src" "$kit/$src/conformance/src"
    cp "$src/Kamotsu.toml" "$kit/$src/"
    cp "$src"/src/*.mkt "$kit/$src/src/"
    cp "$src/conformance/Kamotsu.toml" "$kit/$src/conformance/"
    cp "$src/conformance/src/main.mkt" "$kit/$src/conformance/src/"
done
request=libraries/reqwest/src
mkdir -p "$kit/$request"
cp "$request/rq_bytes.mkt" "$request/rq_bytes.spec.mkt" "$kit/$request/"
date=libraries/actix_web/src
for example in transfer fill search mask codec divrem ledger; do
    src=examples/$example
    mkdir -p "$kit/$src/src"
    cp "$src/Kamotsu.toml" "$kit/$src/"
    cp "$src"/src/*.mkt "$kit/$src/src/"
done
mkdir -p "$kit/$date"
cp "$date/aw_date.mkt" "$date/aw_date.spec.mkt" "$kit/$date/"
mkdir -p "$kit/selfhost" "$kit/$kernel" "$kit/$library" "$kit/$unicode" "$kit/$flate"
cp "$flate/flate_crc.mkt" "$flate/flate_crc.spec.mkt" "$kit/$flate/"
cp "$unicode/ue_tables.mkt" "$unicode/ue_tables.spec.mkt" "$kit/$unicode/"
mkdir -p "$kit/selfhost/maintainer/arithmetic" "$kit/std/collections/tests"
cp std/collections/tests/owned.mkt "$kit/std/collections/tests/"
cp -R selfhost/maintainer/complete-replay "$kit/selfhost/maintainer/"
cp -R selfhost/maintainer/lift-loans "$kit/selfhost/maintainer/"
cp selfhost/maintainer/lift-loans.sh selfhost/maintainer/verifier-source.sh "$kit/selfhost/maintainer/"
cp -R selfhost/maintainer/sliced-focus selfhost/maintainer/intro-classes selfhost/maintainer/grounded-slices selfhost/maintainer/focused-countdown selfhost/maintainer/observed-data selfhost/maintainer/focused-data selfhost/maintainer/context-data selfhost/maintainer/grounded-data selfhost/maintainer/boolean-cases selfhost/maintainer/scalar-frames selfhost/maintainer/relational-context selfhost/maintainer/premise-splits selfhost/maintainer/context-slices selfhost/maintainer/prepared-classes selfhost/maintainer/computed-bounds selfhost/maintainer/class-matrices selfhost/maintainer/class-splits "$kit/selfhost/maintainer/"
cp selfhost/maintainer/arithmetic/kernel.patch "$kit/selfhost/maintainer/arithmetic/"
cp selfhost/maintainer/linear-payload-test.sh selfhost/maintainer/record-transfer-test.sh selfhost/maintainer/linear-handover-test.sh selfhost/maintainer/companion-data-test.sh selfhost/maintainer/proof-namespace-test.sh selfhost/maintainer/clear-buffer-test.sh selfhost/maintainer/selected-buffer-test.sh selfhost/maintainer/buffer-assembly-test.sh selfhost/maintainer/branch-result-test.sh selfhost/maintainer/entry-buffer-test.sh selfhost/maintainer/nested-handles-test.sh selfhost/maintainer/optional-propagation-test.sh selfhost/maintainer/retained-members-test.sh "$kit/selfhost/maintainer/"
cp LICENSE "$kit/"
cp "$kernel/kernel.mkt" "$kit/$kernel/"
for module in kg_crc64 kg_refusal; do
    cp "$library/$module.mkt" "$library/$module.spec.mkt" "$kit/$library/"
done
cp "$out/makoto-seed.c" "$kit/seed.c"
cp -R selfhost/source-pinned "$kit/selfhost/"
cp -R selfhost/norito-pinned selfhost/norito.sources selfhost/norito.witnesses selfhost/norito.direct selfhost/norito.normalized selfhost/norito.bounds selfhost/norito.relations selfhost/norito.ordered selfhost/norito.closed selfhost/norito.encodings selfhost/norito.recurrences selfhost/norito.finite selfhost/norito.list-context selfhost/norito.pairs selfhost/norito.values selfhost/norito.cuts selfhost/norito.inactive selfhost/norito.intervals selfhost/norito.opaque selfhost/norito.selected selfhost/norito.numeric selfhost/norito.domains selfhost/norito.prefix selfhost/norito.relational selfhost/norito.observed selfhost/norito.core selfhost/norito.absent selfhost/norito.updates selfhost/norito.slice selfhost/norito.endpoints selfhost/norito.leaves selfhost/norito.repeated selfhost/norito.outcomes selfhost/norito.equations selfhost/norito.extents selfhost/norito.predicates selfhost/norito.traversal selfhost/norito.suffixes selfhost/norito.validators selfhost/norito.strides selfhost/norito.inverted selfhost/norito.offsets selfhost/norito.forwarded selfhost/norito.marked selfhost/norito.layouts selfhost/norito.joins selfhost/norito.prefixes selfhost/norito.failed selfhost/norito.arrays selfhost/norito.reads selfhost/norito.samples selfhost/norito.folds selfhost/norito.joint selfhost/norito.frames selfhost/norito.successful selfhost/norito.writers selfhost/norito.rejected selfhost/norito.serialized selfhost/norito.payloads selfhost/norito.views selfhost/norito.nested selfhost/norito.reading selfhost/norito.headers selfhost/norito.sealed selfhost/norito.alignment selfhost/norito.stalled selfhost/norito.prefix-tree selfhost/norito.text-owned selfhost/norito.span-controls selfhost/norito.filled selfhost/norito.typed-tag selfhost/norito.entries selfhost/norito.prefix-cases selfhost/norito.joined-tag selfhost/norito.contract-reads selfhost/norito.ring selfhost/norito.empty-digits selfhost/norito.batch selfhost/norito.fold-fields selfhost/norito.packed-step selfhost/norito.row-transition selfhost/norito.pointwise selfhost/norito.prefix-copy selfhost/norito.selector-output selfhost/norito.presets-map selfhost/norito.observed-width selfhost/norito.held-output selfhost/norito.held-scalar selfhost/norito.present-read selfhost/norito.absent-read selfhost/norito.induced-update selfhost/norito.induced-copy selfhost/norito.wrote-byte selfhost/norito.wrote-word selfhost/runtime selfhost/src selfhost/tests selfhost/tools selfhost/*.toml selfhost/*.sh selfhost/*.qualification selfhost/README.md "$kit/selfhost/"
if command -v sha256sum >/dev/null 2>&1; then
    hash=$(sha256sum < "$kit/seed.c")
else
    hash=$(shasum -a 256 < "$kit/seed.c")
fi
printf '%s\n' "${hash%% *}" > "$kit/selfhost/seed.sha256"
cat > "$kit/README.md" <<'END'
# Makoto bootstrap kit

From this directory on a 64-bit Unix host with a C11 compiler and
sha256sum or shasum for the tests, run

    sh selfhost/bootstrap.sh --snapshot
    cmp seed.c target/selfhost/makoto-seed.c
    target/selfhost/makoto-package build-locked selfhost target/selfhost/compiler.seed.lock > rebuilt.c
    cmp seed.c rebuilt.c

The initial C file is generated by a previous Makoto compiler. Trusting that
seed, the supplied qualification pins and the host toolchain is required.
The bootstrap checks reproducibility and runtime behavior, then regenerates
and proves the pinned compiler, driver, statement checkers and audit tool goals. The tools cover selected
verification steps. Full source verification still requires Kamotsu.
See selfhost/README.md for the supported subset and the qualification process.
END
# A stale snapshot must not enter the kit. Recompile the seed in isolation,
# regenerate it from the exact packaged sources, then run every test suite.
(
    cd "$kit"
    sh selfhost/bootstrap.sh --snapshot
    cmp seed.c target/selfhost/makoto-seed.c
)
COPYFILE_DISABLE=1 tar -czf "$work/kit.tar.gz" -C "$work" \
    makoto-seed/README.md makoto-seed/LICENSE makoto-seed/seed.c \
    makoto-seed/selfhost "makoto-seed/$kernel/kernel.mkt" "makoto-seed/$library" "makoto-seed/$unicode" "makoto-seed/$flate" "makoto-seed/$date" makoto-seed/examples "makoto-seed/$request" \
    makoto-seed/libraries/language_tags makoto-seed/libraries/ipaddr makoto-seed/libraries/http1
mv "$work/kit.tar.gz" "$out/makoto-seed.tar.gz"
echo "Wrote $out/makoto-seed.tar.gz"
