#!/bin/sh
# Package the generated C seed separately from the maintained Makoto sources.
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/.." && pwd)
cd "$root"
out=target/toolchain
if [ ! -r "$out/makoto-seed.c" ]; then
    echo 'Build the Makoto seed with toolchain/bootstrap.sh first.' >&2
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
mkdir -p "$kit/toolchain" "$kit/$kernel" "$kit/$library" "$kit/$unicode" "$kit/$flate"
cp "$flate/flate_crc.mkt" "$flate/flate_crc.spec.mkt" "$kit/$flate/"
cp "$unicode/ue_tables.mkt" "$unicode/ue_tables.spec.mkt" "$kit/$unicode/"
mkdir -p "$kit/toolchain/maintainer/arithmetic" "$kit/toolchain/learn" "$kit/std/collections/tests"
cp toolchain/learn/real.mkt "$kit/toolchain/learn/"
cp -R toolchain/word-cases "$kit/toolchain/"
cp toolchain/maintainer/message_arms.mkt toolchain/maintainer/signed_copy_error.mkt \
    toolchain/maintainer/signed_reserved.mkt "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/imported_teacher toolchain/maintainer/nominal_teachers \
    toolchain/maintainer/signed_filled toolchain/maintainer/signed_generic \
    toolchain/maintainer/record_key toolchain/maintainer/indexed_key "$kit/toolchain/maintainer/"
cp std/collections/tests/owned.mkt "$kit/std/collections/tests/"
for module in leb128 symbolic_bytes big_endian binary_io binary64 byte_ranges bytes cartesian \
    cmp json shell_words xorshift64 arm64_flags partial_bits utf8 little_endian file_buffer \
    integer_vector integer integer_literal fixed_width big_bits word_search; do
    cp "std/$module.mkt" "std/$module.spec.mkt" "$kit/std/"
done
cp std/bytes.proof.mkt std/little_endian.proof.mkt "$kit/std/"
cp toolchain/maintainer/standard-source.mkt toolchain/maintainer/standard-payloads "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/integer-vectors toolchain/maintainer/linked-lemma toolchain/maintainer/linked-scripts "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/integer toolchain/maintainer/integer-literals toolchain/maintainer/integer-ranges "$kit/toolchain/maintainer/"
cp toolchain/maintainer/array-types.pins "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/word-results toolchain/maintainer/option-record \
    toolchain/maintainer/source-payload "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/byte-reads toolchain/maintainer/word-product \
    toolchain/maintainer/byte-slices toolchain/maintainer/byte-ranges \
    toolchain/maintainer/index-vectors toolchain/maintainer/terminators \
    toolchain/maintainer/ordering toolchain/maintainer/record-progress "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/u32-vectors toolchain/maintainer/record-forward \
    toolchain/maintainer/boolean-arms toolchain/maintainer/little-endian "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/complete-replay toolchain/maintainer/byte-library "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/http-field "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/word-array "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/segment-array "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/aggregate "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/paired-array "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/linked-wide "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/quarter "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/packed-rounds "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/window-contract "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/digit-contract "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/literal-cell "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/render-contract "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/seek-contract "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/radix-contract "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/prefix-frame "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/limb-contract "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/dense-bytes "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/octet-contract "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/field-links "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/byte-fold "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/arm-values "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/stream-fold "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/nested "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/digest-vectors "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/percent "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/byte-domain "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/codec "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/span "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/retain "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/classify "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/transcode "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/advance "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/mask "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/batch "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/nibble "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/delimiter "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/framing "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/chunk "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/front "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/textscan "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/reply "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/status "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/cursor "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/headercall "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/fieldtag "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/endscan "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/hexprefix "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/linecut "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/numeral "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/packet "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/five "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/overhead "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/wrapper "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/coordinates "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/aligned "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/fixed "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/statements "$kit/toolchain/maintainer/"
cp toolchain/maintainer/verifier-path-status-test.sh "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/control-components toolchain/maintainer/nested-premises \
    toolchain/maintainer/sparse-replay "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/lift-loans "$kit/toolchain/maintainer/"
cp toolchain/maintainer/lift-loans.sh toolchain/maintainer/verifier-source.sh "$kit/toolchain/maintainer/"
cp -R toolchain/maintainer/sliced-focus toolchain/maintainer/intro-classes toolchain/maintainer/grounded-slices toolchain/maintainer/focused-countdown toolchain/maintainer/observed-data toolchain/maintainer/focused-data toolchain/maintainer/context-data toolchain/maintainer/grounded-data toolchain/maintainer/boolean-cases toolchain/maintainer/scalar-frames toolchain/maintainer/relational-context toolchain/maintainer/premise-splits toolchain/maintainer/context-slices toolchain/maintainer/prepared-classes toolchain/maintainer/computed-bounds toolchain/maintainer/class-matrices toolchain/maintainer/class-splits "$kit/toolchain/maintainer/"
cp toolchain/maintainer/arithmetic/kernel.patch "$kit/toolchain/maintainer/arithmetic/"
cp toolchain/maintainer/linear-payload-test.sh toolchain/maintainer/record-transfer-test.sh toolchain/maintainer/linear-handover-test.sh toolchain/maintainer/companion-data-test.sh toolchain/maintainer/proof-namespace-test.sh toolchain/maintainer/clear-buffer-test.sh toolchain/maintainer/selected-buffer-test.sh toolchain/maintainer/buffer-assembly-test.sh toolchain/maintainer/branch-result-test.sh toolchain/maintainer/entry-buffer-test.sh toolchain/maintainer/nested-handles-test.sh toolchain/maintainer/optional-propagation-test.sh toolchain/maintainer/retained-members-test.sh "$kit/toolchain/maintainer/"
cp LICENSE "$kit/"
cp "$kernel/kernel.mkt" "$kit/$kernel/"
for module in kg_crc64 kg_refusal; do
    cp "$library/$module.mkt" "$library/$module.spec.mkt" "$kit/$library/"
done
cp "$out/makoto-seed.c" "$kit/seed.c"
cp -R toolchain/source-pinned "$kit/toolchain/"
cp -R toolchain/norito-pinned toolchain/norito.sources toolchain/norito.witnesses toolchain/norito.direct toolchain/norito.normalized toolchain/norito.bounds toolchain/norito.relations toolchain/norito.ordered toolchain/norito.closed toolchain/norito.encodings toolchain/norito.recurrences toolchain/norito.finite toolchain/norito.list-context toolchain/norito.pairs toolchain/norito.values toolchain/norito.cuts toolchain/norito.inactive toolchain/norito.intervals toolchain/norito.opaque toolchain/norito.selected toolchain/norito.numeric toolchain/norito.domains toolchain/norito.prefix toolchain/norito.relational toolchain/norito.observed toolchain/norito.core toolchain/norito.absent toolchain/norito.updates toolchain/norito.slice toolchain/norito.endpoints toolchain/norito.leaves toolchain/norito.repeated toolchain/norito.outcomes toolchain/norito.equations toolchain/norito.extents toolchain/norito.predicates toolchain/norito.traversal toolchain/norito.suffixes toolchain/norito.validators toolchain/norito.strides toolchain/norito.inverted toolchain/norito.offsets toolchain/norito.forwarded toolchain/norito.marked toolchain/norito.layouts toolchain/norito.joins toolchain/norito.prefixes toolchain/norito.failed toolchain/norito.arrays toolchain/norito.reads toolchain/norito.samples toolchain/norito.folds toolchain/norito.joint toolchain/norito.frames toolchain/norito.successful toolchain/norito.writers toolchain/norito.rejected toolchain/norito.serialized toolchain/norito.payloads toolchain/norito.views toolchain/norito.nested toolchain/norito.reading toolchain/norito.headers toolchain/norito.sealed toolchain/norito.alignment toolchain/norito.stalled toolchain/norito.prefix-tree toolchain/norito.text-owned toolchain/norito.span-controls toolchain/norito.filled toolchain/norito.typed-tag toolchain/norito.entries toolchain/norito.prefix-cases toolchain/norito.joined-tag toolchain/norito.contract-reads toolchain/norito.ring toolchain/norito.empty-digits toolchain/norito.batch toolchain/norito.fold-fields toolchain/norito.packed-step toolchain/norito.row-transition toolchain/norito.pointwise toolchain/norito.prefix-copy toolchain/norito.selector-output toolchain/norito.presets-map toolchain/norito.observed-width toolchain/norito.held-output toolchain/norito.held-scalar toolchain/norito.present-read toolchain/norito.absent-read toolchain/norito.induced-update toolchain/norito.induced-copy toolchain/norito.wrote-byte toolchain/norito.wrote-word toolchain/runtime toolchain/src toolchain/tests toolchain/tools toolchain/*.toml toolchain/*.sh toolchain/*.qualification toolchain/README.md "$kit/toolchain/"
if command -v sha256sum >/dev/null 2>&1; then
    hash=$(sha256sum < "$kit/seed.c")
else
    hash=$(shasum -a 256 < "$kit/seed.c")
fi
printf '%s\n' "${hash%% *}" > "$kit/toolchain/seed.sha256"
cat > "$kit/README.md" <<'END'
# Makoto bootstrap kit

From this directory on a 64-bit Unix host with a C11 compiler and
sha256sum or shasum for the tests, run

    sh toolchain/bootstrap.sh --snapshot
    cmp seed.c target/toolchain/makoto-seed.c
    target/toolchain/makoto-package build-locked toolchain target/toolchain/compiler.seed.lock > rebuilt.c
    cmp seed.c rebuilt.c

The initial C file is generated by a previous Makoto compiler. Trusting that
seed, the supplied qualification pins and the host toolchain is required.
The bootstrap checks reproducibility and runtime behavior, then regenerates
and proves the pinned compiler, driver, statement checkers and audit tool goals. The tools cover selected
verification steps. Full source verification still requires Kamotsu.
See toolchain/README.md for the supported subset and the qualification process.
END
COPYFILE_DISABLE=1 tar -czf "$work/kit.tar.gz" -C "$work" \
    makoto-seed/README.md makoto-seed/LICENSE makoto-seed/seed.c \
    makoto-seed/toolchain makoto-seed/std "makoto-seed/$kernel/kernel.mkt" "makoto-seed/$library" "makoto-seed/$unicode" "makoto-seed/$flate" "makoto-seed/$date" makoto-seed/examples "makoto-seed/$request" \
    makoto-seed/libraries/language_tags makoto-seed/libraries/ipaddr makoto-seed/libraries/http1
# Test the archive itself. A file present only in the staging directory
# must not allow the bootstrap or a regression test to pass.
mkdir "$work/check"
tar -xzf "$work/kit.tar.gz" -C "$work/check"
(
    cd "$work/check/makoto-seed"
    sh toolchain/bootstrap.sh --snapshot
    cmp seed.c target/toolchain/makoto-seed.c
    # Grouped release tests run before bootstrap installs its tools.
    test -x target/toolchain/makoto-release-id
    cmp toolchain/source-pinned/release-id.sources target/toolchain/release-id.seed.lock
)
mv "$work/kit.tar.gz" "$out/makoto-seed.tar.gz"
echo "Wrote $out/makoto-seed.tar.gz"
