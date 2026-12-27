#!/bin/sh
# Bootstrap from an existing Makoto compiler. Keep the proof-checked entry
# point separate from the compiler's experimental, runtime-checked output.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
out=$here/../target/selfhost
mkdir -p "$out"
work=$(mktemp -d "$out/build.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pkg=$work/source
mkdir "$pkg"
cp -R "$here/src" "$here/Kamotsu.toml" "$here/Kotowari.toml" "$pkg/"
"$here/input.sh" "$pkg/src" compiler statements expr storage scan modules symbols tokens number emit lex > "$work/input"

usage() {
    echo "usage: $0 [--snapshot | --seed PATH | --from-kamotsu | --qualify]" >&2
    exit 2
}
if [ "$#" = 0 ]; then
    if [ -x "$out/makoto-seed" ]; then
        set -- --seed "$out/makoto-seed"
    else
        set -- --snapshot
    fi
fi
case "$1" in
    --snapshot)
        [ "$#" = 1 ] || usage
        # The repository stores the compressed generated translation.
        # The portable kit instead supplies an inspectable seed.c at root.
        if [ -f "$here/seed.c.gz" ]; then
            gzip -dc "$here/seed.c.gz" > "$work/starter.c"
        else
            cp "$here/../seed.c" "$work/starter.c"
        fi
        if command -v sha256sum >/dev/null 2>&1; then
            hash=$(sha256sum < "$work/starter.c")
        else
            hash=$(shasum -a 256 < "$work/starter.c")
        fi
        if [ "${hash%% *}" != "$(cat "$here/seed.sha256")" ]; then
            echo 'Bootstrap snapshot digest mismatch.' >&2
            exit 1
        fi
        "${CC:-cc}" -std=c11 -Werror=return-type -O2 "$work/starter.c" -o "$work/start"
        ;;
    --seed)
        [ "$#" = 2 ] || usage
        cp "$2" "$work/start"
        ;;
    --from-kamotsu|--qualify)
        [ "$#" = 1 ] || usage
        tool=$(command -v "${KAMOTSU:-kamotsu}")
        if [ "$1" = --qualify ]; then
            "$tool" --package "$pkg" test --native
            "$tool" --package "$pkg" build --release --native-proofs --unreviewed
            release=$pkg/target/release/makoto_seed
            "$tool" --package "$pkg" verify --unreviewed "$release.ofuda" "$release" --policy "$pkg/Kotowari.toml"
            cp "$release" "$work/start"
            cp "$release.ofuda" "$work/start.ofuda"
            "$tool" --package "$pkg" build --release --locked --unreviewed
            cmp "$work/start" "$release"
            cmp "$work/start.ofuda" "$release.ofuda"
        else
            "$tool" --package "$pkg" build
            cp "$pkg/target/debug/makoto_seed" "$work/start"
        fi
        ;;
    *) usage ;;
esac

# Keep the same source basename and linker output path for both builds.
# Never pass a partial translation to the host compiler.
build_stage() {
    "$1" < "$work/input" > "$work/seed.c"
    "${CC:-cc}" -std=c11 -O2 -Werror=return-type "$work/seed.c" -o "$work/makoto-seed"
}
# A previous seed may still emit the old runtime. Use it to build the
# current compiler once, then qualify two generations of the current emitter.
if [ "$1" = --seed ] || [ "$1" = --snapshot ]; then
    build_stage "$work/start"
    mv "$work/makoto-seed" "$work/start"
fi
build_stage "$work/start"
mv "$work/makoto-seed" "$work/first"
mv "$work/seed.c" "$work/first.c"
build_stage "$work/first"
cmp "$work/first.c" "$work/seed.c"
if [ "$1" = --snapshot ]; then cmp "$work/starter.c" "$work/seed.c"; fi
cmp "$work/first" "$work/makoto-seed"
echo 'Two compiler generations produced identical C and executable bytes.'
"$here/tools.sh" "$work/makoto-seed" "$work" "$pkg"
for suite in test kernel-test library-test extra-test host-test inventory-test manifest-test digest-test witness-test variant-test statement-test guarded-test replay-test graph-test quantified-test; do
    "$here/$suite.sh" "$work/makoto-seed"
done
"$here/number-test.sh" "$work/makoto-seed" "$work/makoto-checked"
"$here/wide-test.sh" "$work/makoto-seed" "$work/makoto-checked"
"$here/result-test.sh" "$work/makoto-seed" "$work/makoto-checked"
"$here/recipe-test.sh" "$work/makoto-package"
"$here/collections-client-test.sh" "$work/makoto-package" "$work/makoto-seed" "$work/makoto-checked"
for suite in standard environment owned-results string-import numeric-import net-import; do
    "$here/$suite-test.sh" "$work/makoto-package" "$work/makoto-checked"
done
for suite in predicate-name extent measure model-integer owner model-chain budget signed-wide field-array enum-record job-vector message vector-range optional-resource nested-match repeat-name slot removal body-close transitions pattern operand payload forward snapshot magnitude loop-clauses array-examples match-fields branch-values record-index pair bigint mutable-bytes field-options local-shadow record-return nested-statement nested-init const-imports array-fields constant-index projection-match scoped-arrays const-totals owned-branch optional-fields methods private-lemma record-vectors call-member index-sequence sample-record record-series record-series-index scalar-call model-capacity checked-propagation generic-record array-contract word-vector signed-vector slot-option word-vector-fields optional-result indexed-section pair-alias pair-owner pair-vector array-clause pair-move later-import pair-replace pair-loan pair-exchange pair-removal pair-rows ghost-input ghost-series optional-owner insert-owner owned-arms map-model chain-view shared-field task-permit; do
    "$here/$suite-test.sh" "$work/makoto-seed" "$work/makoto-checked"
done
"$here/shared-mutex-test.sh" "$work/makoto-seed" "$work/makoto-checked" "$work/makoto-package"
"$here/joined-task-test.sh" "$work/makoto-seed" "$work/makoto-checked" "$work/makoto-package"
"$here/transition-test.sh" "$work/makoto-checked"
"$here/module-graph-test.sh" "$work/makoto-seed" "$work/makoto-checked"
"$here/import-constant-test.sh" "$work/makoto-seed" "$work/makoto-checked"
"$here/services-test.sh" "$work/makoto-seed" "$work/makoto-checked"
"$here/directory-test.sh" "$work/makoto-seed" "$work/makoto-checked"
"$here/tree-test.sh" "$work/makoto-package"
"$here/literal-test.sh" "$work/makoto-seed" "$work/makoto-checked"
"$here/claims-test.sh" "$work/makoto-claims"
"$here/examples-test.sh" "$work/makoto-examples"
"$here/derive-test.sh" "$work/makoto-derive"
"$here/argument-order-test.sh" "$work/makoto-derive"
"$here/catalog-bound-test.sh" "$work/makoto-derive"
for suite in frames classes splits; do
    "$here/$suite-test.sh" "$work/makoto-seed"
done
for suite in archive-coverage archive-data archive-options archive-models archive-forward archive-cases archive-domain archive-refinement archive-radix archive-ground archive-tables archive-context archive-masks archive-initial archive-transfer archive-empty archive-stored archive-region archive-growing archive-interval archive-guards archive-folds archive-lengths archive-composed archive-prefixes archive-agreements archive-records archive-constants archive-entries archive-powers archive-scales archive-reads archive-evaluated archive-wide archive-outputs archive-ranged archive-paired archive-probe archive-width archive-stripe archive-carry archive-selected archive-layout archive-stride archive-padded archive-checked archive-stepped archive-slots archive-returned archive-packed archive-writes archive-extended archive-finished archive-word archive-lookups archive-matched archive-seven archive-inlined archive-choices archive-headers archive-routed archive-walking archive-tails archive-leading archive-bulk archive-flags archive-utf archive-room archive-wrapped archive-offsets archive-packet archive-joint archive-octets archive-visible archive-opened; do
    "$here/$suite-test.sh" "$work/makoto-derive"
done
"$here/sliced-focus-test.sh" "$work/makoto-seed"
"$here/countdown-test.sh" "$work/makoto-seed"
"$here/observed-data-test.sh" "$work/makoto-seed"
"$here/focused-data-test.sh" "$work/makoto-seed"
"$here/context-data-test.sh" "$work/makoto-seed"
"$here/cases-test.sh" "$work/makoto-seed"
"$here/archive-test.sh" "$work/makoto-seed" "$work/makoto-claims" "$work/makoto-derive"
"$here/norito-definitions-test.sh" "$work/makoto-models" "$work/makoto-package"
"$here/archive-replay-test.sh" "$work/makoto-derive" "$work/makoto-models"
"$here/revision-test.sh" "$work/makoto-derive"
if [ "$1" = --snapshot ]; then
    "$work/makoto-derive" qualified "$work/input" "$here/seed.qualification"
    "$work/makoto-derive" qualified "$work/tool-build/resolved" "$here/package.qualification"
    "$here/verifier-test.sh" "$work"
fi
for suite in enum-test extended-test records-test; do
    "$here/$suite.sh" "$work/makoto-seed" "$work/makoto-package" "$work/makoto-checked"
done
"$here/date-test.sh" "$work/makoto-seed" "$work/makoto-checked"
"$here/reqwest-test.sh" "$work/makoto-seed" "$work/makoto-checked"
"$here/fill-test.sh" "$work/makoto-seed" "$work/makoto-checked"
"$here/search-test.sh" "$work/makoto-seed" "$work/makoto-checked"
"$here/mask-test.sh" "$work/makoto-seed" "$work/makoto-checked"
"$here/codec-test.sh" "$work/makoto-seed" "$work/makoto-checked"
"$here/divrem-test.sh" "$work/makoto-seed" "$work/makoto-checked"
"$here/ledger-test.sh" "$work/makoto-seed" "$work/makoto-checked"
"$here/decreases-test.sh" "$work/makoto-seed" "$work/makoto-checked"
"$here/language-tags-test.sh" "$work/makoto-seed" "$work/makoto-package" "$work/makoto-checked"
"$here/language-proof-test.sh" "$work/makoto-derive" "$work/makoto-package" "${LANGUAGE_TAGS_DIR:-$here/../libraries/language_tags}"
"$here/ipaddr-test.sh" "$work/makoto-seed" "$work/makoto-package" "$work/makoto-checked"
"$here/ipaddr-proof-test.sh" "$work/makoto-derive" "$work/makoto-package" "${IPADDR_DIR:-$here/../libraries/ipaddr}"
"$here/http1-test.sh" "$work/makoto-seed" "$work/makoto-package" "$work/makoto-checked"
for scope in bytes head request response chunked target fields framing ordered writer package; do
    "$here/http1-$scope-test.sh" "$work/makoto-derive" "$work/makoto-package" "${HTTP1_DIR:-$here/../libraries/http1}"
done
"$here/source-test.sh" "$work"
"$here/scalar-test.sh" "$work/makoto-seed" "$work/makoto-package"
"$here/signed-test.sh" "$work/makoto-seed" "$work/makoto-package"
"$here/flate-test.sh" "$work/makoto-seed" "$work/makoto-package"
"$here/prove-test.sh" "$work/makoto-prove" "$work/makoto-direct"
"$here/bundle-test.sh" "$work/makoto-seed" "$work/makoto-audit"
"$here/package-test.sh" "$work/makoto-seed" "$work/makoto-package"
"$here/parent-test.sh" "$work/makoto-package"
"$here/explicit-test.sh" "$work/makoto-seed" "$work/makoto-package"
if [ "$1" = --qualify ]; then
    # Kamotsu just independently verified this exact immutable generation.
    identity=$(basename "$(readlink "$pkg/target/release")")
    "$work/makoto-integrity" "$release.ofuda" "$identity" "$release" "$release.evidence" "$pkg"
    "$work/makoto-derive" replay "$release.ofuda" "$identity" "$release" "$release.evidence" "$pkg"
fi

mv "$work/seed.c" "$out/makoto-seed.c"
for file in "$work"/makoto-* "$work"/*.seed.lock; do
    mv "$file" "$out/"
done
echo "Built the experimental compiler, package driver and verification tools in $out"
