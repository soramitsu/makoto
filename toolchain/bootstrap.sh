#!/bin/sh
# Bootstrap from an existing Makoto compiler. Keep the proof-checked entry
# point separate from the compiler's experimental, runtime-checked output.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
out=$here/../target/toolchain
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
    # Keep seed.c for the generation checks and link from the release basename.
    cp "$work/seed.c" "$work/program.c"
    "${CC:-cc}" -std=c11 -O2 -Werror=return-type "$work/program.c" -o "$work/makoto-seed"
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
"$here/finite-test.sh" "$work/makoto-seed" "$work/makoto-checked"
"$here/wide-test.sh" "$work/makoto-seed" "$work/makoto-checked"
"$here/result-test.sh" "$work/makoto-seed" "$work/makoto-checked"
"$here/recipe-test.sh" "$work/makoto-package"
"$here/source-pins-test.sh" "$work/makoto-package"
"$here/port-pins-test.sh" "$work/makoto-package"
"$here/contract-attribute-test.sh" "$work/makoto-seed" "$work/makoto-checked" "$work/makoto-package"
"$here/collections-client-test.sh" "$work/makoto-package" "$work/makoto-seed" "$work/makoto-checked"
sh "$here/byte-map-client-test.sh" "$work/makoto-package" "$work/makoto-seed" "$work/makoto-checked"
for suite in std-bytes std-byte-pattern std-zip; do
    sh "$here/$suite-client-test.sh" "$work/makoto-package" "$work/makoto-seed" "$work/makoto-checked"
done
for suite in standard environment owned-results string-import numeric-import standard-client net-import; do
    "$here/$suite-test.sh" "$work/makoto-package" "$work/makoto-checked"
done
for suite in predicate-name companion-site foreign-model model-scalar model-record optional-array-example match-arithmetic borrowed-snapshot match-field-array matched-argument range-table wide-entry pattern-copy assert-implication field-snapshot array-store empty-array-contract empty-optional bound-array match-field-repeat guarded-option record-loan quantified-record bounded-integer integer-exists index-shadow prefix-model conditional-word model-array-left linear-direct-acquisition linear-error-transfer proof-pattern scalar-snapshot last-record payload-scope contract-arm contract-branch clause-arithmetic nested-snapshot assert-chain model-array-update option-slots grouped-guard optional-model-equal optional-absence match-statement call-copy constant-component closed-result-example clause-let grouped-array grouped-compare typed-model-let boolean-sequence model-field-equal extent measure array-example array-assign array-model model-integer owner model-chain budget signed-wide field-array enum-record linear-enum quantified-match job-vector message vector-range open-range record-unpack choice guarded-owner exchange-field optional-resource nested-match repeat-name slot removal body-close transitions pattern operand narrow loan-copy model-copy model-index model-projection optional-model optional-argument prior-member linear-example fixed-rows fixed-snapshot array-pair record-snapshot proof-locals optional-flag proof-repeat proof-subrange index-binding index-hint qualified-assert assert-hint slice-records scalar-traits scalar-pair call-index integer-push sequence-branch integer-update fixed-update fixed-branch field-equality index-option qualified-example table-rows row-return request-dispatch empty-proposal empty-contract payload forward snapshot magnitude loop-clauses array-examples match-fields branch-values record-index pair bigint mutable-bytes field-options local-shadow record-return nested-statement nested-init const-imports array-fields constant-index projection-match scoped-arrays const-totals field-totals qualified-table optional-enum array-lemma qualified-header local-example option-lemma byte-join affine-scope byte-projection empty-word-field return-buffer maintainer/linear-handover maintainer/companion-data maintainer/proof-namespace maintainer/clear-buffer maintainer/selected-buffer maintainer/buffer-assembly maintainer/branch-result maintainer/entry-buffer maintainer/nested-handles maintainer/optional-propagation maintainer/retained-members companion-import owned-branch optional-fields methods private-lemma record-vectors call-member index-sequence sample-record grouped-record record-series record-series-index scalar-call model-capacity checked-propagation generic-record array-contract word-vector signed-vector slot-option word-vector-fields optional-result indexed-section pair-alias pair-owner pair-vector array-clause pair-move later-import pair-replace pair-loan pair-exchange pair-removal pair-rows ghost-input ghost-example table-update model-loan parameter-move model-slice record-input error-arm mutex-name ghost-series optional-owner insert-owner owned-arms byte-return import-constant index-option map-model chain-view shared-field task-permit; do
    "$here/$suite-test.sh" "$work/makoto-seed" "$work/makoto-checked"
done
"$here/shared-mutex-test.sh" "$work/makoto-seed" "$work/makoto-checked" "$work/makoto-package"
"$here/joined-task-test.sh" "$work/makoto-seed" "$work/makoto-checked" "$work/makoto-package"
"$here/transition-test.sh" "$work/makoto-checked"
sh "$here/strict-dependencies-test.sh" "$work/makoto-package"
sh "$here/strict-local-test.sh" "$work/makoto-package"
sh "$here/standard-module-test.sh" "$work/makoto-package"
sh "$here/root-proof-test.sh" "$work/makoto-package"
sh "$here/root-contract-test.sh" "$work/makoto-package"
sh "$here/scoped-enum-test.sh" "$work/makoto-package"
sh "$here/strict-library-test.sh" "$work/makoto-package"
for suite in proof-values proof-row-proposals integer-branches slice-snapshot mixed-row integer-offset limit-array fixed-ghost indexed-row array-rows entry-update ghost-empty nested-hints projected-row ghost-choice ghost-field ghost-guard ghost-local ghost-predicate \
    ghost-row-choice ghost-row-lifetime lifted-word record-call record-equality \
    nested-update word-option return-word borrowed-byte-queue direct-match else-guard entry-views fixed-write \
    ghost-invariant ghost-model ghost-rows inferred-rows middle-argument proof-array \
    record-argument record-update returned-rows root-model sequence-views signed-range \
    type-emission word-loop word-snapshot empty-arm fixed-match indexed-buffer \
    leading local-option match-buffer nested-views paired-guard replace-loan replace \
    scoped-buffers single-init table tail-argument; do
    sh "$here/$suite-test.sh" "$work/makoto-seed" "$work/makoto-checked"
done
CHECKED=0 sh "$here/ghost-forward-test.sh" "$work/makoto-seed"
CHECKED=1 sh "$here/ghost-forward-test.sh" "$work/makoto-checked"
sh "$here/composite-proposals-test.sh" "$work/makoto-checked"
for suite in big-record big-unsigned-array named-rows nested-vector-loans index-view quad-fields fresh-option-record \
    empty-u64 grouped-conditional root-companion signed-subrange word-slice-proposals optional-proposals \
    fresh-owned-option nested-value record-vector-option quad-view conditional-chain local-byte-row guard-right insert-row qualified; do
    sh "$here/$suite-test.sh" "$work/makoto-seed" "$work/makoto-checked"
done
"$here/module-graph-test.sh" "$work/makoto-seed" "$work/makoto-checked"
"$here/import-constant-test.sh" "$work/makoto-seed" "$work/makoto-checked"
"$here/services-test.sh" "$work/makoto-seed" "$work/makoto-checked"
"$here/directory-test.sh" "$work/makoto-seed" "$work/makoto-checked"
"$here/tree-test.sh" "$work/makoto-package"
"$here/literal-test.sh" "$work/makoto-seed" "$work/makoto-checked"
"$here/claims-test.sh" "$work/makoto-claims"
"$here/examples-test.sh" "$work/makoto-examples"
sh "$here/derive-test.sh" "$work/makoto-derive"
"$here/frame-index-test.sh" "$work/makoto-derive"
"$here/profile-number-test.sh" "$work/makoto-derive"
"$here/body-scope-test.sh" "$work/makoto-derive"
"$here/body-walk-test.sh" "$work/makoto-derive"
"$here/body-width-test.sh" "$work/makoto-derive"
sh "$here/body-order-test.sh" "$work/makoto-derive"
"$here/body-signed-test.sh" "$work/makoto-derive" "$work/makoto-package"
"$here/proof-frames-test.sh" "$work/makoto-derive" "$work/makoto-package"
"$here/product-measure-test.sh" "$work/makoto-derive" "$work/makoto-package"
"$here/argument-order-test.sh" "$work/makoto-derive"
"$here/catalog-bound-test.sh" "$work/makoto-derive"
for suite in frames classes splits; do
    "$here/$suite-test.sh" "$work/makoto-seed"
done
for suite in archive-coverage archive-data archive-options archive-models archive-forward archive-cases archive-domain archive-refinement archive-radix archive-ground archive-tables archive-context archive-masks archive-initial archive-transfer archive-empty archive-stored archive-region archive-growing archive-interval archive-guards archive-folds archive-lengths archive-composed archive-prefixes archive-agreements archive-records archive-constants archive-entries archive-powers archive-scales archive-reads archive-evaluated archive-wide archive-outputs archive-ranged archive-paired archive-probe archive-width archive-stripe archive-carry archive-selected archive-layout archive-stride archive-padded archive-checked archive-stepped archive-slots archive-returned archive-packed archive-writes archive-extended archive-finished archive-word archive-lookups archive-matched archive-seven archive-inlined archive-choices archive-headers archive-routed archive-walking archive-tails archive-leading archive-bulk archive-flags archive-utf archive-room archive-wrapped archive-offsets archive-packet archive-joint archive-octets archive-visible archive-opened archive-inspected archive-sealed archive-folded archive-rounds archive-observed archive-pairings archive-limits archive-subranges archive-counted archive-marked archive-spelling archive-formatted archive-covered archive-descending archive-framing archive-encoded archive-decoded archive-capacities archive-prefixed archive-characters archive-textual archive-spanned archive-tagged archive-refused archive-resized archive-nested archive-framed archive-mismatch archive-viewed archive-damaged archive-segmented archive-compared archive-streaming archive-delivered archive-sealing archive-prepared archive-interrupted archive-stalled archive-owned archive-fitted archive-spliced archive-advanced archive-reserved archive-reverted archive-joined archive-doubled archive-flagged archive-tagwidth archive-filtered archive-restored archive-delimited archive-validated archive-tagstore archive-tagread archive-fixedprefix archive-continuations archive-lastgroup archive-backfilled archive-childterms archive-mapterms archive-iterators archive-wrapping archive-dense archive-sizes archive-forwarding archive-presets archive-samefield archive-opening archive-advancing archive-elements archive-inherited archive-accrued archive-consumed archive-packing archive-digitstep archive-layoutcheck; do
    "$here/$suite-test.sh" "$work/makoto-derive"
done
"$here/sliced-focus-test.sh" "$work/makoto-seed"
"$here/grounded-slices-test.sh" "$work/makoto-seed"
"$here/intro-classes-test.sh" "$work/makoto-seed"
"$here/relational-context-test.sh" "$work/makoto-seed"
"$here/premise-splits-test.sh" "$work/makoto-seed"
"$here/context-slices-test.sh" "$work/makoto-seed"
"$here/prepared-classes-test.sh" "$work/makoto-seed"
"$here/control-components-test.sh" "$work/makoto-seed"
"$here/nested-premises-test.sh" "$work/makoto-seed"
"$here/computed-bounds-test.sh" "$work/makoto-seed" --computed
"$here/countdown-test.sh" "$work/makoto-seed"
"$here/observed-data-test.sh" "$work/makoto-seed"
"$here/focused-data-test.sh" "$work/makoto-seed"
"$here/context-data-test.sh" "$work/makoto-seed"
"$here/cases-test.sh" "$work/makoto-seed"
"$here/archive-test.sh" "$work/makoto-seed" "$work/makoto-claims" "$work/makoto-derive"
"$here/norito-definitions-test.sh" "$work/makoto-models" "$work/makoto-package"
"$here/source-archive-test.sh" "$work/makoto-derive"
"$here/source-binary-test.sh" "$work/makoto-derive"
"$here/source-weakening-test.sh" "$work/makoto-seed"
"$here/source-model-test.sh" "$work/makoto-derive"
"$here/source-model-v2-test.sh" "$work/makoto-derive"
"$here/source-library-v4-test.sh" "$work/makoto-derive"
"$here/source-library-v5-test.sh" "$work/makoto-derive"
"$here/source-library-v6-test.sh" "$work/makoto-derive"
"$here/source-library-v7-test.sh" "$work/makoto-derive"
"$here/source-library-v8-test.sh" "$work/makoto-derive"
"$here/source-library-v9-test.sh" "$work/makoto-derive"
"$here/source-library-v10-test.sh" "$work/makoto-derive"
"$here/source-library-v11-test.sh" "$work/makoto-derive"
"$here/source-library-v12-test.sh" "$work/makoto-derive"
"$here/source-library-test.sh" "$work/makoto-derive"
"$here/source-library-v2-test.sh" "$work/makoto-derive"
"$here/source-library-v3-test.sh" "$work/makoto-derive"
"$here/source-build-test.sh" "$work/makoto-derive" "$work/makoto-package" "$work/makoto-seed" "$work/makoto-checked"
"$here/archive-replay-test.sh" "$work/makoto-derive" "$work/makoto-models"
"$here/complete-replay-test.sh" "$work/makoto-derive" "$work/makoto-package" "$work/makoto-reissue"
"$here/maintainer/verifier-path-status-test.sh" "$work/makoto-derive"
"$here/source-evidence-test.sh" "$work/makoto-derive" "$work/makoto-package" "$work/makoto-reissue"
"$here/source-groups-test.sh" "$work/makoto-derive" "$work/makoto-package" "$work/makoto-reissue"
"$here/source-library-evidence-test.sh" "$work/makoto-derive" "$work/makoto-package" "$work/makoto-reissue"
"$here/source-adler-evidence-test.sh" "$work/makoto-derive" "$work/makoto-package" "$work/makoto-reissue"
"$here/source-ctr-evidence-test.sh" "$work/makoto-derive" "$work/makoto-package" "$work/makoto-reissue"
"$here/source-unicode-evidence-test.sh" "$work/makoto-derive" "$work/makoto-package" "$work/makoto-reissue"
"$here/source-crc-evidence-test.sh" "$work/makoto-derive" "$work/makoto-package" "$work/makoto-reissue"
"$here/source-arrayvec-evidence-test.sh" "$work/makoto-derive" "$work/makoto-package" "$work/makoto-reissue"
"$here/source-choice-evidence-test.sh" "$work/makoto-derive" "$work/makoto-package" "$work/makoto-reissue"
sh "$here/source-selection-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-selection-plan-test.sh" "$work/makoto-derive"
sh "$here/source-evidence-lock-test.sh" "$work/makoto-derive"
sh "$here/source-selected-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-model-export-test.sh" "$work/makoto-derive"
sh "$here/source-archive-export-test.sh" "$work/makoto-derive"
sh "$here/record-reductions-test.sh" "$work/makoto-derive" "$work/makoto-reissue"
sh "$here/source-model-selections-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-field-update-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-candidate-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-archive-v14-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-classification-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-model-v3-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-model-v4-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-model-v5-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-archive-v15-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-archive-v16-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-word-array-test.sh" "$work/makoto-derive"
sh "$here/source-archive-v17-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-archive-v18-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-archive-v19-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-archive-v20-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-archive-v21-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-archive-v22-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-archive-v23-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-archive-v24-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-paired-array-test.sh" "$work/makoto-derive"
sh "$here/source-linked-wide-test.sh" "$work/makoto-derive"
sh "$here/source-archive-v26-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-quarter-test.sh" "$work/makoto-derive"
sh "$here/source-archive-v27-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-packed-rounds-test.sh" "$work/makoto-derive"
sh "$here/source-archive-v28-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-window-contract-test.sh" "$work/makoto-derive"
sh "$here/source-digit-contract-test.sh" "$work/makoto-derive"
sh "$here/source-literal-cell-test.sh" "$work/makoto-derive"
sh "$here/source-render-contract-test.sh" "$work/makoto-derive"
sh "$here/source-seek-contract-test.sh" "$work/makoto-derive"
sh "$here/source-radix-contract-test.sh" "$work/makoto-derive"
sh "$here/source-prefix-frame-test.sh" "$work/makoto-derive"
sh "$here/source-limb-contract-test.sh" "$work/makoto-derive"
sh "$here/source-dense-bytes-test.sh" "$work/makoto-derive"
sh "$here/source-octet-contract-test.sh" "$work/makoto-derive"
sh "$here/source-field-links-test.sh" "$work/makoto-derive"
sh "$here/source-byte-fold-test.sh" "$work/makoto-derive"
sh "$here/source-arm-values-test.sh" "$work/makoto-derive"
sh "$here/source-stream-fold-test.sh" "$work/makoto-derive"
sh "$here/source-nested-test.sh" "$work/makoto-derive"
sh "$here/source-digest-vectors-test.sh" "$work/makoto-derive"
sh "$here/source-percent-test.sh" "$work/makoto-derive"
sh "$here/source-byte-domain-test.sh" "$work/makoto-derive"
sh "$here/source-codec-test.sh" "$work/makoto-derive"
sh "$here/source-span-test.sh" "$work/makoto-derive"
sh "$here/source-retain-test.sh" "$work/makoto-derive"
sh "$here/source-classify-test.sh" "$work/makoto-derive"
sh "$here/source-transcode-test.sh" "$work/makoto-derive"
sh "$here/source-advance-test.sh" "$work/makoto-derive"
sh "$here/source-mask-test.sh" "$work/makoto-derive"
sh "$here/source-batch-test.sh" "$work/makoto-derive"
sh "$here/source-nibble-test.sh" "$work/makoto-derive"
sh "$here/source-delimiter-test.sh" "$work/makoto-derive"
sh "$here/source-framing-test.sh" "$work/makoto-derive"
sh "$here/source-chunk-test.sh" "$work/makoto-derive"
sh "$here/source-front-test.sh" "$work/makoto-derive"
sh "$here/source-textscan-test.sh" "$work/makoto-derive"
sh "$here/source-reply-test.sh" "$work/makoto-derive"
sh "$here/source-status-test.sh" "$work/makoto-derive"
sh "$here/source-cursor-test.sh" "$work/makoto-derive"
sh "$here/source-headercall-test.sh" "$work/makoto-derive"
sh "$here/source-fieldtag-test.sh" "$work/makoto-derive"
sh "$here/source-endscan-test.sh" "$work/makoto-derive"
sh "$here/source-hexprefix-test.sh" "$work/makoto-derive"
sh "$here/source-linecut-test.sh" "$work/makoto-derive"
sh "$here/source-numeral-test.sh" "$work/makoto-derive"
sh "$here/source-packet-test.sh" "$work/makoto-derive"
sh "$here/source-five-test.sh" "$work/makoto-derive"
sh "$here/source-overhead-test.sh" "$work/makoto-derive"
sh "$here/source-wrapper-test.sh" "$work/makoto-derive"
sh "$here/source-coordinates-test.sh" "$work/makoto-derive"
sh "$here/source-aligned-test.sh" "$work/makoto-derive"
sh "$here/source-fixed-test.sh" "$work/makoto-derive"
sh "$here/source-statements-test.sh" "$work/makoto-derive"
sh "$here/source-assertions-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-results-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-result-widths-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-scalar-import-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-subview-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-extent-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-variant-fields-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-lemma-record-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-indexed-record-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-length-arithmetic-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-formal-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-local-vectors-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-guarded-field-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-shared-field-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-view-length-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-loop-edges-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-discard-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-literal-slots-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-indexed-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-indexed-slots-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-fixed-words-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-fixed-records-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-counted-arrays-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-counted-steps-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-word-results-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-counted-ranges-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-option-record-test.sh" "$work/makoto-derive" "$work/makoto-package" "$here/../std"
sh "$here/source-byte-reads-test.sh" "$work/makoto-derive" "$work/makoto-package" "$here/../std"
sh "$here/source-array-types-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-big-bits-test.sh" "$work/makoto-derive" "$work/makoto-package" "$here/../std"
sh "$here/source-word-product-test.sh" "$work/makoto-derive" "$work/makoto-package" "$here/../std"
sh "$here/source-byte-slices-test.sh" "$work/makoto-derive" "$work/makoto-package" "$here/../std"
sh "$here/source-byte-vectors-test.sh" "$work/makoto-derive" "$work/makoto-package" "$here/../std"
sh "$here/source-byte-ranges-test.sh" "$work/makoto-derive" "$work/makoto-package" "$here/../std"
sh "$here/source-index-vectors-test.sh" "$work/makoto-derive" "$work/makoto-package" "$here/../std"
sh "$here/source-terminators-test.sh" "$work/makoto-derive" "$work/makoto-package" "$here/../std"
sh "$here/source-ordering-test.sh" "$work/makoto-derive" "$work/makoto-package" "$here/../std"
sh "$here/source-u32-vectors-test.sh" "$work/makoto-derive" "$work/makoto-package" "$here/../std"
sh "$here/source-boolean-arms-test.sh" "$work/makoto-derive" "$work/makoto-package" "$here/../std"
sh "$here/source-record-forward-test.sh" "$work/makoto-derive" "$work/makoto-package" "$here/../std"
sh "$here/source-little-endian-test.sh" "$work/makoto-derive" "$work/makoto-package" "$here/../std"
sh "$here/source-byte-library-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-file-buffer-test.sh" "$work/makoto-derive" "$work/makoto-package" "$here/../std"
sh "$here/source-integer-vectors-test.sh" "$work/makoto-derive" "$work/makoto-package" "$here/../std"
sh "$here/source-integer-literals-test.sh" "$work/makoto-derive" "$work/makoto-package" "$here/../std"
sh "$here/source-integer-ranges-test.sh" "$work/makoto-derive" "$work/makoto-package" "$here/../std"
sh "$here/source-integer-test.sh" "$work/makoto-derive" "$work/makoto-package" "$here/../std"
sh "$here/source-linked-scripts-test.sh" "$work/makoto-derive" "$work/makoto-package" "$here/../std"
sh "$here/source-linked-lemma-test.sh" "$work/makoto-derive" "$work/makoto-package" "$here/../std"
sh "$here/source-record-progress-test.sh" "$work/makoto-derive" "$work/makoto-package" "$here/../std"
sh "$here/source-payload-test.sh" "$work/makoto-derive" "$here/../std" "$work/makoto-package"
sh "$here/source-last-windows-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-field-rollback-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-cyclic-field-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-generated-series-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-constructor-result-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-written-record-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-materialized-record-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-uniform-lists-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-initial-block-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-block-successor-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-block-finish-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-offset-arrays-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-offset-steps-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-conditional-list-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-disjoint-writes-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-counter-increment-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-counter-return-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-clipped-counter-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-counter-progress-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-zero-record-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-buffer-record-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-buffer-result-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-cyclic-series-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-cyclic-fold-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-remaining-entry-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-pending-slice-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-matches-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-ranges-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-metrics-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-exits-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-comparison2-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-observation-loop-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-state-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-plan-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-scope-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-machine-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-views-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-archive-v31-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-clauses-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-segment-array-test.sh" "$work/makoto-derive"
sh "$here/source-aggregate-test.sh" "$work/makoto-derive"
sh "$here/source-model-v7-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-nullary-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-graph-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-http-field-test.sh" "$work/makoto-derive" "$work/makoto-package"
sh "$here/source-decimal-test.sh" "$work/makoto-derive" "$work/makoto-package"
"$here/source-release-test.sh" "$work"
sh "$here/grouped-identity-test.sh" "$work"
sh "$here/check-frontend-test.sh" "$work/tool-build/check-frontend" "$work/makoto-validate" "$work/makoto-checked"
sh "$here/share-test.sh" "$work/tool-build/select-rules"
"$here/constructor-producer-test.sh" "$work/makoto-reissue"
"$here/selector-eligibility-test.sh" "$work/makoto-reissue"
"$here/selector-order-test.sh" "$work/makoto-reissue"
"$here/repeat-budget-test.sh" "$work/makoto-reissue"
"$here/sparse-replay-test.sh" "$work/makoto-derive" "$work/makoto-seed"
"$here/revision-test.sh" "$work/makoto-derive"
if [ "$1" = --snapshot ]; then
    "$work/makoto-derive" qualified "$work/input" "$here/seed.qualification"
    "$work/makoto-derive" qualified "$work/tool-build/resolved" "$here/package.qualification"
    # Bind the qualified streams to their original manifests and
    # source logs too. The verifier releases bytes only after proof.
    "$work/makoto-derive" source-binary-input-v1 "$pkg" "$here/source-pinned/compiler.binary" > "$work/compiler.verified"
    cmp "$work/compiler.verified" "$work/input"
    "$work/makoto-derive" source-binary-input-v1 "$work/tool-build/package" "$here/source-pinned/package.binary" > "$work/driver.verified"
    cmp "$work/driver.verified" "$work/tool-build/resolved"
    # Independently rebuild each translation from the source bytes
    # held by the verifier. A failed proof must stop before codegen.
    "$work/makoto-derive" source-binary-build-v1 "$pkg" "$here/source-pinned/compiler.binary" > "$work/verified-seed.c"
    cmp "$work/verified-seed.c" "$work/seed.c"
    "$work/makoto-derive" source-binary-build-v1 "$work/tool-build/package" "$here/source-pinned/package.binary" > "$work/verified-driver.c"
    cmp "$work/verified-driver.c" "$work/tool-build/package.c"
    # Compare every ordered group, including the final example group,
    # with the independent inventory before emitting either translation.
    "$work/makoto-derive" verify-stream-v1 "$work/compiler.verified" "$here/source-pinned/compiler.stream" --build > "$work/stream-seed.c"
    cmp "$work/stream-seed.c" "$work/seed.c"
    "$work/makoto-derive" verify-stream-v1 "$work/driver.verified" "$here/source-pinned/package.stream" --build > "$work/stream-driver.c"
    cmp "$work/stream-driver.c" "$work/tool-build/package.c"
    # Resolve, authenticate, prove and compile in one process.
    "$work/makoto-derive" verify-locked-v1 "$pkg" "$work/compiler.seed.lock" "$here/source-pinned/compiler.stream" --build > "$work/locked-seed.c"
    cmp "$work/locked-seed.c" "$work/seed.c"
    "$work/makoto-derive" verify-locked-v1 "$work/tool-build/package" "$work/package.seed.lock" "$here/source-pinned/package.stream" --build > "$work/locked-driver.c"
    cmp "$work/locked-driver.c" "$work/tool-build/package.c"
    echo 'Verified both source packages and reproduced both C translations.'
    # Check both the projection generator and the compiler it produced.
    # Regenerate each inventory from the locked package before comparing C.
    validation_pins=$here/source-pinned
    for name in check_frontend validation; do
        emitted=$name
        if [ "$name" = validation ]; then emitted=validate; fi
        "$work/makoto-derive" verify-locked-v1 "$work/tool-build/$name" \
            "$validation_pins/$name.sources" "$validation_pins/$name.stream" \
            --build > "$work/$name.verified.c"
        cmp "$work/$name.verified.c" "$work/tool-build/$emitted.c"
    done
    cmp "$validation_pins/validation.sources" "$work/validate.seed.lock"
    echo 'Verified the frontend generator and reproduced the silent checker.'
    "$here/verifier-test.sh" "$work"
fi
for compiler in makoto-seed makoto-checked; do
    sh "$here/tuple-enum-test.sh" "$work/$compiler"
done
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
"$here/package-test.sh" "$work/makoto-seed" "$work/makoto-package" "$work/makoto-checked"
"$here/parent-test.sh" "$work/makoto-package"
"$here/explicit-test.sh" "$work/makoto-seed" "$work/makoto-package"
if [ "$1" = --qualify ]; then
    # Kamotsu just independently verified this exact immutable generation.
    identity=$(basename "$(readlink "$pkg/target/release")")
    "$work/makoto-integrity" "$release.ofuda" "$identity" "$release" "$release.evidence" "$pkg"
    "$work/makoto-derive" replay-complete-v36 "$release.ofuda" "$identity" "$release" "$release.evidence" "$pkg"
fi

mv "$work/seed.c" "$out/makoto-seed.c"
for file in "$work"/makoto-* "$work"/*.seed.lock; do
    mv "$file" "$out/"
done
echo "Built the experimental compiler, package driver and verification tools in $out"
