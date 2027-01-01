#!/bin/sh
# Independent HOL replay. No dependent kernel, theorem archive or proof
# generator is linked into the trusted metatheorem checker.
set -eu
tmp=$1
src=$2
cd "$tmp"
case $(ulimit -s) in
    unlimited) ;;
    *) if [ "$(ulimit -s)" -lt 32768 ]; then ulimit -S -s 32768; fi ;;
esac
: > derivations
: > claims
./reflect < "$src/../kernel.mkt" > small-check
./reflect < "$src/../terms.mkt" > archive-check
cat small-check archive-check > guards.def
./reflect cache < "$src/../terms.mkt" > flags.def
./reflect names < "$src/../kernel.mkt" > names.def
./reflect head < "$src/../kernel.mkt" > head.def
./reflect head < "$src/../terms.mkt" >> head.def
for part in guards flags names; do cmp "$part.def" "$src/$part.proof"; done
./telescopes < "$src/../kernel.mkt" > telescopes.def
./telescopes syntax < "$src/../kernel.mkt" > telescopes-kt.def
./telescopes proof < "$src/../kernel.mkt" > telescopes-kt.proof
./recursor < "$src/../kernel.mkt" > recursor.def
./evaluate < "$src/../terms.mkt" > evaluate.def
./jointread < "$src/../joint.mkt" > joint.def
./reductions < "$src/../kernel.mkt" > reductions.def
./rows < "$src/../kernel.mkt" > rows.def
./rows < "$src/../terms.mkt" >> rows.def
./frameread < "$src/../kernel.mkt" > framing.def
./frameread < "$src/../joint.mkt" >> framing.def
./lexread < "$src/../kernel.mkt" > lexing.def
./lexread < "$src/../joint.mkt" > joint-lexing.def
cmp lexing.def joint-lexing.def
./spellread < "$src/../kernel.mkt" > spelling.def
./spellread < "$src/../joint.mkt" >> spelling.def
./parseread < "$src/../kernel.mkt" > parse.def
./parseread joint < "$src/../joint.mkt" > joint-parse.def
cmp parse.def joint-parse.def
./requestread < "$src/../kernel.mkt" > requests.def
./requestread < "$src/../joint.mkt" > joint-requests.def.tmp
cmp requests.def joint-requests.def.tmp
./pathread < "$src/../joint.mkt" > imports.def
./pathread < "$src/../graph.mkt" >> imports.def
./stateread < "$src/../kernel.mkt" > parser-state.def
./stateread < "$src/../joint.mkt" > joint-state.tmp
cmp parser-state.def joint-state.tmp
./declread < "$src/../kernel.mkt" > prefix.def
./jdeclread < "$src/../joint.mkt" > joint-prefix.def
./moderead < "$src/../kernel.mkt" > modes.def
./storeread < "$src/../graph.mkt" > graph-store.def
./limitread < "$src/../graph.mkt" > graph-bounds.def
./entryread < "$src/../kernel.mkt" > entry.def
./appendread < "$src/../joint.mkt" > append.def
for part in scope atoms construct numerals name-ops name-seek; do
    : > "$part.def"
done
for source in kernel joint; do
    ./scoperead < "$src/../$source.mkt" >> scope.def
    ./atomread < "$src/../$source.mkt" >> atoms.def
    ./noderead < "$src/../$source.mkt" >> construct.def
    ./digitsread < "$src/../$source.mkt" >> numerals.def
    ./nameread < "$src/../$source.mkt" >> name-ops.def
    ./seekread < "$src/../$source.mkt" >> name-seek.def
done
./archiveread < "$src/../terms.mkt" > archive.def
./graphread < "$src/../graph.mkt" > graph.def
./hostread < dependent.c > host-vector.def
./mainread < dependent.c > host-input.def
./runread < dependent.c > driver-scan.def
./skipread < dependent.c > driver-skip.def
./initread < dependent.c > driver-fill.def
./initread stores < dependent.c > invert-zn-code.def
./telread < dependent.c > loader-read.def
./primread < dependent.c > loader-lookup.def
./primread ops < dependent.c > invert-c-code.def
./primread app < dependent.c > app-dispatch
test ! -s app-dispatch
./nodestore < dependent.c > invert-e-code.def
./nodestore bucket < dependent.c > invert-zc-code.def
./nodestore walk < dependent.c > invert-zg-code.def
./nodestore reserve < dependent.c > invert-zt-select.def
./headread < dependent.c > invert-h-code.def
./headread let < dependent.c > invert-j-code.def
./headread replace < dependent.c > invert-k-code.def
./headread close < dependent.c > invert-l-code.def
./headread beta < dependent.c > invert-n-code.def
./headread app < dependent.c > invert-s-code.def
./headread equal < dependent.c > invert-t-code.def
./headread structural < dependent.c > invert-u-code.def
./headread neutral < dependent.c > invert-v-code.def
./headread speculate < dependent.c > invert-x-code.def
./headread fresh < dependent.c > invert-z-code.def
./telescopes rows < "$src/../kernel.mkt" > source.rows
./telread rows < dependent.c > emitted.rows
cmp source.rows emitted.rows
./telescopes text < "$src/../kernel.mkt" > loader-batch.def
for part in logic sets trace pairs telescopes naturals reductions quotient inductive propositional arithmetic evaluate \
    levels binders calculus hierarchy levelgraph interpretation conversion soundness model \
    substitution quotation recursor flow paths guards admission evaluator cache rows environment \
    signature branches locals machine witness telescopes-kt bootstrap memory status flags comparison spine names \
    declarations scan joint phases certificates head offdomain bytes framing lexing spelling parse \
    cursors sections graph archive traversal elaboration expressions parameters refinement archive-typing \
    reader grammar grammar-cursor parse-values scope atoms construct numerals resolution instantiation \
    requests joint-step readers joint-requests imports path-levels external \
    active threading packed-atoms parser-state active-results decl-sort active-requests active-joint \
    prefix prefix-body modes prefix-loop prefix-memory prefix-sound joint-prefix \
    installed plain-check plain-loop plain-sound \
    graph-store graph-bounds graph-flat graph-link graph-record graph-walk graph-archive \
    graph-fold graph-join graph-queries graph-decls graph-joint graph-sound \
    plain-run entry append cert-route kernel-entry \
    arena-flow arena-run arena-parse arena-pass arena-atoms arena-sound \
    name-base name-fields name-ops name-seek name-view name-install name-lookup name-use \
    name-push name-frame name-history name-resolve name-check \
    name-balance name-path name-observe name-report name-length name-storage \
    name-vector name-nesting name-coherent name-combined name-selected \
    name-growth name-preserve name-stable \
    reader-path reader-slice reader-pass reader-frame reader-atom reader-loop \
    reader-parse reader-binder reader-leaf reader-intro reader-replay reader-result reader-profiles \
    reader-top reader-install reader-request reader-small reader-joint \
    reader-state reader-decl reader-ask reader-segment reader-run reader-sound \
    reader-memory reader-block reader-fields reader-compact reader-probe \
    reader-consistency reader-plain reader-cert reader-entry \
    host-vector host-input host-args host-main host-sound \
    host-reserve host-reach host-witness \
    driver-scan driver-index driver-skip driver-step driver-bounds driver-loop \
    driver-plain driver-cert driver-map driver-call driver-sound \
    driver-fill driver-zero driver-arena driver-start \
    loader-read loader-chain loader-store loader-kind loader-call loader-step loader-batch loader-lookup \
    loader-access loader-startup loader-host loader-sound loader-schema loader-canonical \
    loader-agreement loader-words loader-forms loader-reduction \
    loader-prefix loader-sequence loader-during loader-entry \
    invert-layer invert-unroll invert-plain invert-skip invert-word invert-bytes \
    invert-spell invert-names invert-focus invert-token invert-atom invert-extent \
    invert-render invert-term invert-wrap invert-key invert-local invert-env \
    invert-fixed-index invert-fixed-table invert-fixed invert-class invert-modes invert-tail \
    invert-arrow invert-args invert-spine invert-open invert-frame invert-group \
    invert-keyword invert-arrow-class invert-spine-class invert-intro invert-next invert-bind \
    invert-binder-class \
    invert-forms invert-grammar invert-lookup invert-stable invert-batch invert-sound \
    invert-fields invert-unique invert-dictionary invert-concrete invert-answer invert-ready \
    invert-infer invert-resolved invert-range invert-node invert-created invert-direct \
    invert-offset invert-finite invert-pack invert-keep invert-physical invert-address \
    invert-flat \
    invert-hit invert-early invert-cached \
    invert-repeat invert-reload invert-emitted invert-again invert-twice \
    invert-add invert-buffer invert-bounds invert-access invert-backing \
    invert-closure invert-fuel invert-physical-write invert-rule-buffer invert-operands invert-entered \
    invert-cache-guard invert-loose-preserved invert-fuel-pair \
    invert-commit invert-rule-index invert-hit-result invert-recheck invert-checked-entry invert-branches \
    invert-effect invert-filled invert-call invert-synth \
    invert-fresh-cache invert-priority invert-fixed-sum invert-dispatch invert-executed invert-forced \
    invert-fresh \
    invert-slice-offset invert-slice-frame invert-slice-neighbor invert-slice-assign invert-slice-edit invert-slice-tail \
    invert-slice-branches invert-slice-run invert-slice-fresh \
    invert-c-order invert-c-limit invert-c-diff invert-c-write invert-c-machine invert-c-fail \
    invert-c-forward invert-c-ops \
    invert-c-code invert-c-tags invert-c-fields invert-c-memo invert-c-enter invert-c-tail \
    invert-c-cold invert-c-after invert-c-trace invert-c-fresh invert-c-boundary invert-c-endpoints \
    invert-c-offsets invert-c-go invert-c-probe invert-c-fetch invert-c-choose invert-c-store \
    invert-c-warm invert-c-start invert-c-twice invert-c-typed \
    invert-c-primitive invert-c-argument invert-c-loose invert-c-live invert-c-prepare invert-c-reuse \
    invert-c-registered invert-c-hit \
    invert-c-resume invert-c-pair invert-c-persist invert-c-both \
    invert-d-agree invert-d-closed invert-d-fold invert-d-advance invert-d-chain invert-d-complete \
    invert-d-initial invert-d-unique invert-d-emit \
    invert-d-flat invert-d-slice invert-d-row invert-d-fields invert-d-handles invert-d-write \
    invert-d-image invert-d-heap \
    invert-d-origin invert-d-mask invert-d-frame invert-d-pushed invert-d-return invert-d-invariant \
    invert-d-prepare invert-d-preserve \
    invert-d-primitive invert-d-resolved invert-d-both \
    invert-d-live invert-d-start invert-d-registered invert-d-source invert-d-transport invert-d-access \
    invert-d-select \
    invert-d-computed \
    invert-d-trace invert-d-blank invert-d-cold invert-d-observed \
    invert-e-base invert-e-declared invert-e-wrap invert-e-prior invert-e-write invert-e-reserve \
    invert-e-undo invert-e-block invert-e-aligned invert-e-append \
    invert-e-code invert-e-insert invert-e-added invert-e-edit invert-e-growth invert-e-change \
    invert-e-bridge invert-e-lookup \
    invert-e-open invert-e-trace invert-e-next invert-e-walk invert-e-node invert-e-follow \
    invert-e-realize invert-e-before invert-e-present \
    invert-e-resume invert-e-select invert-e-carry invert-e-observed invert-e-computed \
    invert-e-bucket invert-e-scan invert-e-larger invert-e-log invert-e-followed invert-e-boot \
    invert-e-route invert-e-ready invert-e-end invert-e-verified invert-e-twice \
    invert-f-seed invert-f-empty invert-f-one invert-f-fields invert-f-blank invert-f-clear \
    invert-f-initial invert-f-join invert-f-advance invert-f-only invert-f-quiet invert-f-segment \
    invert-f-walk \
    invert-f-begin invert-f-renew invert-f-parse invert-f-facts invert-f-push invert-f-thread \
    invert-f-self invert-f-headhit invert-f-headedit invert-f-five invert-f-pair invert-f-conserve \
    invert-f-probe invert-f-after invert-f-store invert-f-change invert-f-cold invert-f-stop \
    invert-f-return invert-f-run invert-f-step invert-f-boot invert-f-loaded \
    invert-f-observed invert-f-computed \
    invert-f-visible invert-f-later invert-f-final invert-f-sound \
    invert-g-before invert-g-probe invert-g-direct invert-g-sequence invert-g-step \
    invert-g-batch invert-g-adapt invert-g-sound \
    invert-h-guard invert-h-memo invert-h-inspect invert-h-tags invert-h-raw invert-h-miss \
    invert-h-put invert-h-level \
    invert-h-code invert-h-hit invert-h-finish invert-h-direct \
    invert-h-probe invert-h-run invert-h-trace \
    invert-h-register invert-h-adapt invert-h-sound \
    invert-h-room invert-h-enter invert-h-return invert-h-reload invert-h-save invert-h-branch \
    invert-h-offsets invert-h-invoke invert-h-after invert-h-twice invert-h-reduced \
    invert-h-typed invert-h-seed invert-h-fit invert-h-decode invert-h-computed \
    invert-j-zeta invert-j-carry invert-j-publish invert-j-finish \
    invert-j-cell invert-j-rows invert-j-store invert-j-edit invert-j-fields \
    invert-j-code invert-j-post \
    invert-j-open invert-j-resume \
    invert-j-cached invert-j-unpack invert-j-move invert-j-frame invert-j-writes invert-j-direct \
    invert-j-join invert-j-tree \
    invert-j-head invert-j-run invert-j-miss invert-j-result invert-j-advance invert-j-sound \
    invert-k-tree invert-k-open invert-k-link invert-k-compose invert-k-limit invert-k-depth \
    invert-k-quote invert-k-leaf invert-k-reuse invert-k-layout invert-k-code \
    invert-k-children invert-k-return invert-k-advance invert-k-opens invert-k-sound invert-k-example \
    invert-l-close invert-l-graph invert-l-offset invert-l-leaf invert-l-local invert-l-code \
    invert-l-found invert-l-children invert-l-return invert-l-advance invert-l-walk invert-l-example \
    invert-l-type invert-l-quote invert-l-tail invert-l-product invert-l-body invert-l-pi \
    invert-l-sound invert-l-round invert-l-undo \
    invert-m-index invert-m-join invert-m-leaves invert-m-fork invert-m-exact invert-m-open \
    invert-m-under \
    invert-m-family invert-m-across invert-m-domain invert-m-sound \
    invert-m-identity invert-m-skip invert-m-top invert-m-return invert-m-computed \
    invert-n-code invert-n-unpack invert-n-open invert-n-beta invert-n-store invert-n-kids \
    invert-n-decode \
    invert-n-invoke invert-n-cold invert-n-done invert-n-syntax \
    invert-n-chain invert-n-args invert-n-move invert-n-replay \
    invert-n-distinct invert-n-finish invert-n-redex invert-n-advance invert-n-sound \
    invert-n-self invert-n-depth invert-n-warm invert-n-memo invert-n-zero invert-n-dispatch \
    invert-n-call invert-n-return invert-n-example invert-n-identity invert-n-computed \
    invert-o-ascent invert-o-domain invert-o-sort \
    invert-o-pair invert-o-apply invert-o-skip \
    invert-o-room invert-o-top invert-o-lambda invert-o-infer invert-o-entry \
    invert-o-check invert-o-computed \
    invert-q-cached invert-q-argument invert-q-seen invert-q-first invert-q-demand \
    invert-q-embed invert-q-advance invert-q-sound \
    invert-s-fields invert-s-tail invert-s-code invert-s-next invert-s-compare invert-s-function \
    invert-s-opened \
    invert-s-trace invert-s-rule \
    invert-s-call invert-s-argument invert-s-store invert-s-pi invert-s-distinct \
    invert-s-invoke invert-s-sub invert-s-finish invert-s-post invert-s-writes \
    invert-s-saved invert-s-branch invert-s-miss invert-s-hit invert-s-route \
    invert-s-decide invert-s-advance invert-s-induct invert-s-judgment invert-s-sound \
    invert-t-code invert-t-enter invert-t-skip invert-t-pair invert-t-trace invert-t-rule \
    invert-t-heads invert-t-compare invert-t-equality \
    invert-t-direct invert-t-empty invert-t-sound \
    invert-u-loads invert-u-tags invert-u-code invert-u-rest invert-u-front invert-u-trace \
    invert-u-rule invert-u-heads invert-u-child invert-u-stable invert-u-left invert-u-moved \
    invert-u-checked invert-u-block \
    invert-u-pair invert-u-enter invert-u-step invert-u-tree invert-u-equality invert-u-sound \
    invert-v-avoid invert-v-skip invert-v-code invert-v-save invert-v-trace invert-v-cold \
    invert-v-rule invert-v-join invert-v-build invert-v-rebuild invert-v-publish invert-v-call \
    invert-v-advance invert-v-sound \
    invert-w-route invert-w-node invert-w-observed invert-w-build invert-w-sound \
    invert-x-chain invert-x-gate invert-x-first invert-x-second invert-x-scan invert-x-meet \
    invert-x-code invert-x-arith invert-x-next \
    invert-x-zero invert-x-fields invert-x-later invert-x-walk invert-x-end invert-x-carry invert-x-shift \
    invert-x-congruent invert-x-true invert-x-reject invert-x-false invert-x-turn invert-x-run \
    invert-x-post invert-x-yes invert-x-resume invert-x-join invert-x-peel invert-x-iterate \
    invert-x-loop \
    invert-x-front invert-x-check invert-x-tree invert-x-children invert-x-dispatch invert-x-disagree \
    invert-x-different \
    invert-x-negative invert-x-ordinary invert-x-advance invert-x-equality invert-x-sound \
    invert-y-direct invert-y-invoke invert-y-tail invert-y-injective invert-y-open invert-y-bodies \
    invert-y-after invert-y-rule invert-y-decode invert-y-stable invert-y-block \
    invert-y-kids invert-y-agree invert-y-earlier invert-y-result invert-y-pair invert-y-advance \
    invert-y-equality invert-y-sound \
    invert-z-code invert-z-limit invert-z-store invert-z-bound invert-z-step invert-z-fields \
    invert-z-route invert-z-node invert-z-observed invert-z-preserve invert-z-local invert-z-permit \
    invert-z-nodecall invert-z-fresh invert-z-sound \
    invert-za-occurs invert-za-tick invert-za-append invert-za-increment invert-za-leaf invert-za-born \
    invert-za-start invert-za-idle invert-za-insert invert-za-history invert-za-counter invert-za-sound \
    invert-zb-init invert-zb-links invert-zb-hit invert-zb-edit invert-zb-node invert-zb-columns \
    invert-zb-read invert-zb-tick invert-zb-action invert-zb-history invert-zb-prefix invert-zb-zero \
    invert-zb-extend invert-zb-sound \
    invert-zc-charge invert-zc-arith invert-zc-fold invert-zc-code invert-zc-index invert-zc-initial \
    invert-zc-tick invert-zc-publish invert-zc-lookup invert-zc-exec invert-zc-traces invert-zc-calls \
    invert-zc-history invert-zc-sound \
    invert-zd-depth invert-zd-step invert-zd-growth invert-zd-update invert-zd-grow invert-zd-frame \
    invert-zd-tick invert-zd-moves invert-zd-history invert-zd-bound invert-zd-uniform invert-zd-family \
    invert-zd-post invert-zd-sound \
    invert-ze-decision invert-ze-cases invert-ze-key invert-ze-fork invert-ze-gate invert-ze-node \
    invert-ze-tree invert-ze-result invert-ze-call invert-ze-alloc invert-ze-sound \
    invert-zf-edit invert-zf-read invert-zf-node invert-zf-request invert-zf-initial invert-zf-effect \
    invert-zf-weak invert-zf-six invert-zf-reset invert-zf-raw invert-zf-infer invert-zf-updates \
    invert-zf-erase invert-zf-history invert-zf-lift invert-zf-keys invert-zf-preserve invert-zf-allocate \
    invert-zf-adapt invert-zf-change invert-zf-domain invert-zf-sound \
    invert-zg-read invert-zg-path invert-zg-code invert-zg-step invert-zg-loop invert-zg-exclusive \
    invert-zg-start invert-zg-bind invert-zg-program invert-zg-away invert-zg-insert invert-zg-reserve \
    invert-zg-push invert-zg-miss invert-zg-decision invert-zg-looked invert-zg-project invert-zg-projection \
    invert-zg-exec \
    invert-zh-cell invert-zh-end invert-zh-step invert-zh-eight invert-zh-publish invert-zh-keep \
    invert-zh-frame invert-zh-push invert-zh-reuse invert-zh-empty invert-zh-bound invert-zh-then \
    invert-zh-node \
    invert-zi-prefix invert-zi-copy invert-zi-grow invert-zi-still invert-zi-transfer invert-zi-space \
    invert-zi-build invert-zi-head invert-zi-reread invert-zi-insert invert-zi-link invert-zi-scan \
    invert-zi-found invert-zi-miss invert-zi-hit invert-zi-parts invert-zi-project invert-zi-range \
    invert-zi-layout invert-zi-cases invert-zi-observed invert-zi-safe invert-zi-history invert-zi-contracts \
    invert-zi-sound \
    invert-zj-max invert-zj-lower invert-zj-tags invert-zj-values invert-zj-posted invert-zj-cases \
    invert-zj-op invert-zj-contracts invert-zj-sound \
    invert-zk-reach invert-zk-call invert-zk-history invert-zk-lift invert-zk-contracts invert-zk-counter \
    invert-zk-memo invert-zk-reserve invert-zk-fill invert-zk-vectors invert-zk-origin invert-zk-seed \
    invert-zk-sound \
    invert-zl-length invert-zl-address invert-zl-layout invert-zl-reserve invert-zl-eight \
    invert-zl-post invert-zl-op invert-zl-quiet invert-zl-induct invert-zl-boot invert-zl-lift \
    invert-zl-valid invert-zl-contracts invert-zl-sound \
    invert-zm-exact invert-zm-room invert-zm-slice invert-zm-init invert-zm-origin invert-zm-sound \
    invert-zn-fill invert-zn-reserve invert-zn-pair invert-zn-cells invert-zn-writes invert-zn-keep \
    invert-zn-separated invert-zn-code invert-zn-bounds invert-zn-init invert-zn-sound \
    invert-zo-peak invert-zo-unique invert-zo-scan invert-zo-stable invert-zo-quiet invert-zo-zero \
    invert-zo-publish invert-zo-index invert-zo-length invert-zo-memo invert-zo-observe invert-zo-post \
    invert-zo-heads invert-zo-entry invert-zo-sound \
    invert-zp-schedule invert-zp-buffer invert-zp-resume invert-zp-fit invert-zp-state invert-zp-commit \
    invert-zp-initial invert-zp-miss invert-zp-op invert-zp-promote invert-zp-store invert-zp-history \
    invert-zp-reachable invert-zp-inputs invert-zp-sound \
    invert-zq-state invert-zq-bound invert-zq-lift invert-zq-contracts invert-zq-seed invert-zq-sound \
    invert-zr-max invert-zr-steps invert-zr-bind invert-zr-dispatch invert-zr-pair invert-zr-meta \
    invert-zr-exit invert-zr-post invert-zr-op invert-zr-lift invert-zr-sound \
    invert-zs-read invert-zs-path invert-zs-reject invert-zs-step invert-zs-loop invert-zs-prefix \
    invert-zs-lookup invert-zs-node invert-zs-execute invert-zs-convert invert-zs-sound \
    invert-zt-guard invert-zt-half invert-zt-select invert-zt-grow invert-zt-reserve \
    invert-zt-insert invert-zt-lookup invert-zt-node invert-zt-convert invert-zt-sound \
    invert-zu-frame invert-zu-move invert-zu-model invert-zu-grow invert-zu-cont \
    invert-zu-reserve invert-zu-put invert-zu-eight invert-zu-sequence invert-zu-append \
    invert-zv-rel invert-zv-tags invert-zv-pair invert-zv-publish invert-zv-meta \
    invert-zv-loop invert-zv-head invert-zv-once invert-zv-path invert-zv-view \
    invert-zv-commit invert-zv-reserve invert-zv-scan invert-zv-choose invert-zv-close \
    invert-zv-return invert-zv-opened invert-zv-miss invert-zv-run invert-zv-descriptor \
    invert-zv-node invert-zv-slot invert-zv-carry invert-zv-input invert-zv-tick \
    invert-zv-edit invert-zv-change invert-zv-issue invert-zv-history \
    invert-zw-read invert-zw-result invert-zw-call invert-zw-follow \
    invert-zy-flow invert-zy-reads invert-zy-nodes invert-zy-finish \
    invert-zy-walk invert-zy-induct invert-zy-make invert-zy-step \
    invert-zy-closing invert-zy-tree invert-zy-close invert-zy-wrapper \
    invert-zy-tail invert-zy-start invert-zy-open invert-zy-lambda \
    invert-zaa-input invert-zaa-observe invert-zaa-loose invert-zaa-carry invert-zaa-sound \
    invert-zab-names invert-zab-fresh invert-zab-link invert-zab-keep \
    invert-zab-construct invert-zab-trace invert-zab-sound \
    invert-zac-trace invert-zac-cover invert-zac-plain invert-zac-run \
    invert-zac-edit invert-zac-initial invert-zac-fresh invert-zac-memo \
    invert-zac-history invert-zac-extend invert-zac-columns invert-zac-guard \
    invert-zac-laws invert-zac-logical invert-zac-transfer invert-zac-physical-fresh \
    invert-zac-physical-memo invert-zac-calls invert-zac-physical invert-zac-reach \
    invert-zac-sound \
    invert-zad-flow invert-zad-walk invert-zad-induct invert-zad-opening \
    invert-zad-open invert-zad-events invert-zad-closing invert-zad-sort \
    invert-zad-save invert-zad-call invert-zad-route invert-zad-physical \
    invert-zad-writes invert-zad-result invert-zad-trace invert-zad-link \
    invert-zad-row invert-zad-carry invert-zad-end invert-zad-finish \
    invert-zad-fields invert-zad-sound \
    invert-zae-across invert-zae-open invert-zae-close invert-zae-before \
    invert-zae-move invert-zae-fresh invert-zae-bound invert-zae-sort \
    invert-zae-input invert-zae-older invert-zae-issue invert-zae-link \
    invert-zae-kids invert-zae-sound \
    invert-zaf-env invert-zaf-requote invert-zaf-carry invert-zaf-domain \
    invert-zaf-across invert-zaf-run invert-zaf-local invert-zaf-exit \
    invert-zaf-end invert-zaf-return invert-zaf-views invert-zaf-let \
    invert-zaf-app invert-zaf-child invert-zaf-finish invert-zaf-cache \
    invert-zaf-read invert-zaf-lookup invert-zaf-scope invert-zaf-write \
    invert-zaf-lift invert-zaf-expose invert-zaf-leaf invert-zaf-before \
    invert-zaf-cold invert-zaf-sound \
    invert-zag-keep invert-zag-repeat invert-zag-empty invert-zag-sound \
    invert-zah-hit invert-zah-store invert-zah-point invert-zah-weaken \
    invert-zah-step invert-zah-enter invert-zah-edit invert-zah-track \
    invert-zah-sound \
    invert-zai-base invert-zai-enter invert-zai-read invert-zai-lam \
    invert-zai-limit invert-zai-bind invert-zai-open invert-zai-close \
    invert-zai-world invert-zai-extend invert-zai-fork invert-zai-local \
    invert-zai-root invert-zai-return invert-zai-across invert-zai-domain \
    invert-zai-pair invert-zai-lambda invert-zai-fields invert-zai-probe \
    invert-zai-saved invert-zai-identity invert-zai-push invert-zai-stack \
    invert-zai-pull invert-zai-localrun invert-zai-binder invert-zai-sound \
    invert-zaj-keep invert-zaj-issue invert-zaj-trace invert-zaj-empty \
    invert-zaj-closed invert-zaj-right invert-zaj-sort invert-zaj-table \
    invert-zaj-before invert-zaj-at invert-zaj-fresh invert-zaj-domain \
    invert-zaj-fields invert-zaj-lift invert-zaj-reach invert-zaj-gate \
    invert-zaj-end invert-zaj-physical invert-zaj-binder invert-zaj-local \
    invert-zaj-stable invert-zaj-run invert-zaj-buckets invert-zaj-permit \
    invert-zaj-writes invert-zaj-sound \
    invert-zak-carry invert-zak-empty invert-zak-memo invert-zak-induct \
    invert-zak-sort invert-zak-identity invert-zak-local invert-zak-raise \
    invert-zak-code invert-zak-start invert-zak-move invert-zak-universe \
    invert-zak-join invert-zak-fork invert-zak-binder invert-zak-step \
    invert-zak-run invert-zak-sound invert-zak-lift invert-zak-guard \
    invert-zak-lam invert-zak-fixed invert-zak-switch invert-zak-layer \
    invert-zak-project invert-zak-recursive \
    invert-zal-family invert-zal-arm invert-zal-quote invert-zal-level \
    invert-zal-form invert-zal-product invert-zal-step invert-zal-run \
    invert-zal-sound invert-zal-fields invert-zal-choice invert-zal-layer \
    invert-zal-binder invert-zal-dispatch invert-zal-recursive \
    invert-zam-steps invert-zam-view invert-zam-fields invert-zam-open \
    invert-zam-arg invert-zam-flat invert-zam-beta invert-zam-collect \
    invert-zam-resume invert-zam-cold invert-zam-let invert-zam-layer \
    invert-zam-reduce invert-zam-sort invert-zam-binder invert-zam-lambda \
    invert-zam-reduced invert-zam-identity invert-zam-dispatch invert-zam-recursive \
    invert-zan-boot invert-zan-carry invert-zan-pointer invert-zan-read \
    invert-zan-grow invert-zan-move invert-zan-edit invert-zan-post \
    invert-zan-history invert-zan-lookup invert-zan-hit invert-zan-evidence \
    invert-zan-sort \
    invert-zao-induct invert-zao-edit invert-zao-cases invert-zao-let \
    invert-zao-beta invert-zao-quiet invert-zao-record invert-zao-state \
    invert-zao-access invert-zao-warm invert-zao-publish invert-zao-resume \
    invert-zao-leaf invert-zao-binding invert-zao-application invert-zao-run \
    invert-zao-start invert-zao-quote invert-zao-sort invert-zao-frame \
    invert-zao-sound \
    invert-zap-path invert-zap-next invert-zap-sort invert-zap-read \
    invert-zap-sound \
    invert-zaq-walk invert-zaq-promote invert-zaq-enter \
    invert-zaq-step invert-zaq-combine invert-zaq-site \
    invert-zaq-store invert-zaq-local invert-zaq-raise \
    invert-zaq-binder invert-zaq-lambda invert-zaq-dispatch \
    invert-zaq-parse invert-zaq-start invert-zaq-index \
    invert-zaq-reads invert-zaq-root invert-zaq-recursive \
    invert-zar-frame invert-zar-apart invert-zar-slot \
    invert-zar-guard invert-zar-permit invert-zar-lift \
    invert-zar-tags invert-zar-safe invert-zar-trail \
    invert-zar-move invert-zar-fresh invert-zar-head \
    invert-zar-reads invert-zar-travel invert-zar-root \
    invert-zar-ready invert-zar-out invert-zar-binder \
    invert-zar-lambda invert-zar-dispatch invert-zar-save \
    invert-zar-recursive \
    invert-zas-live invert-zas-write invert-zas-change \
    invert-zas-reach invert-zas-sort invert-zas-carry \
    invert-zas-resume invert-zas-hit invert-zas-binding \
    invert-zas-application invert-zas-run invert-zas-domain \
    invert-zas-fresh invert-zas-reads invert-zas-binder \
    invert-zas-lambda invert-zas-dispatch invert-zas-recursive \
    invert-zat-guard invert-zat-permit invert-zat-lift \
    invert-zat-site invert-zat-choice invert-zat-raise \
    invert-zat-binder invert-zat-lambda invert-zat-dispatch \
    invert-zat-recursive \
    invert-zau-leaves invert-zau-body invert-zau-product \
    invert-zau-lambda invert-zau-step invert-zau-grow \
    invert-zau-dispatch invert-zau-recursive \
    invert-zav-exit invert-zav-bounds invert-zav-kids \
    invert-zav-fetch invert-zav-all invert-zav-local \
    invert-zav-open invert-zav-body invert-zav-product \
    invert-zav-lambda invert-zav-step invert-zav-recursive \
    invert-zaw-live invert-zaw-change invert-zaw-reach \
    invert-zaw-operands invert-zaw-head invert-zaw-save \
    invert-zaw-hit invert-zaw-leaves invert-zaw-track \
    invert-zaw-product invert-zaw-lambda invert-zaw-read \
    invert-zaw-body invert-zaw-tails invert-zaw-run \
    invert-zaw-dispatch invert-zaw-physical invert-zaw-recursive \
    invert-zax-depth invert-zax-let invert-zax-beta \
    invert-zax-head invert-zax-physical invert-zax-recursive \
    invert-zay-length invert-zay-range invert-zay-tags \
    invert-zay-write invert-zay-common invert-zay-leaves \
    invert-zay-body invert-zay-head invert-zay-tails \
    invert-zay-run invert-zay-history invert-zay-recursive \
    invert-zaz-empty invert-zaz-width invert-zaz-observed invert-zaz-lift \
    invert-zaz-slot invert-zaz-copy invert-zaz-log invert-zaz-step \
    invert-zaz-node invert-zaz-tags invert-zaz-guards invert-zaz-state \
    invert-zaz-tree invert-zaz-build invert-zaz-entry invert-zaz-clear \
    invert-zaz-gate invert-zaz-recursive \
    invert-zba-traverse invert-zba-telescope invert-zba-sequence invert-zba-lookup \
    invert-zba-count invert-zba-startup invert-zba-first; do
    if [ -f "$part.def" ]; then
        printf '; begin %s\n' "$part" >> derivations
        cat "$part.def" >> derivations
        printf '; end %s\n' "$part" >> derivations
    fi
    case "$part" in guards|flags|names|graph) continue ;; esac
    case "$part" in
        telescopes-kt) cat "$part.proof" >> derivations ;;
        *) cat "$src/$part.proof" >> derivations ;;
    esac
    printf '\n' >> derivations
    case "$part" in logic|calculus|interpretation|conversion|flow|paths|status|grammar) continue ;; esac
    grep -q '^(check ' "$src/$part.goal"
    cat "$src/$part.goal" >> claims
    printf '\n' >> claims
done
frame() {
    cat "$1"
    printf '\000'
    cat "$2"
}
frame derivations claims > valid
./meta < valid
# The explicit book mode exports the checked input before the
# refusal suite reuses the scratch files. Normal tests continue.
if [ "${3:-}" = --book ]; then exit 0; fi
count=0
refuse() {
    rc=0
    ./meta < invalid > log 2>&1 || rc=$?
    if [ "$rc" != 1 ]; then
        echo "Expected proof refusal for $1, got $rc" >&2
        cat log >&2
        exit 1
    fi
    count=$((count+1))
}
# Logical controls exercise capture under nested binders, generalization
# under assumptions, polymorphic predicates, and proof/term separation.
cat > base <<'PROOF'
(sort S)
(const c S)
(def bot Prop (Pi p Prop p))
(thm ident (Pi p Prop (-> p p)) (fn p Prop h p h))
(thm second (Pi x S y S p (-> S Prop) (-> (p y) (p y)))
  (fn x S y S p (-> S Prop) h (p y) h))
(thm outer (Pi p Prop (-> p (Pi q Prop p))) (fn p Prop h p q Prop h))
(thm nested (Pi a Prop b Prop (-> a a)) (fn a Prop b Prop h a (outer a h b)))
PROOF
printf '%s\n' '(check nested (Pi x Prop y Prop (-> x x)))' > goal
frame base goal > valid
./meta < valid > log
while read -r extra; do
    cat base > altered
    printf '%s\n' "$extra" >> altered
    frame altered goal > invalid
    refuse "$extra"
done <<'CASES'
(axiom hole bot)
(const hole bot)
(thm admitted bot)
(thm loop bot loop)
(thm escape bot h)
(thm false bot (let p bot p))
(thm fake bot (fn p Prop p))
(thm illegal (Pi p Prop (-> p bot)) (fn p Prop h p p Prop h))
(thm capture (Pi a Prop b Prop (-> a b)) (fn a Prop b Prop h a (outer a h b)))
(thm ignored bot (let x (c c) ident))
(thm ident bot ident)
(def prop Prop Prop)
(type unary (-> S))
(def unaryProp Prop (-> bot))
(def cycle Prop cycle)
(def arbitrary S (fn p Prop h p h))
(def rescue Prop (fn h bot bot))
(thm wrong (Pi x S y S p (-> S Prop) (-> (p x) (p y))) second)
(thm swapped (Pi x S y S p (-> S Prop) (-> (p x) (p y))) (fn x S y S p (-> S Prop) h (p x) (second x y p h)))
(def break (-> S S) (fn x S Prop S Prop))
(check ident (Pi p Prop (-> p p)))
CASES
for goal in '' '(check missing bot)' '(check ident bot)' '(check bot bot)' '(def fake Prop bot)'; do
    printf '%s\n' "$goal" > altered
    frame base altered > invalid
    refuse "goal: $goal"
done
cp base invalid
refuse unframed
printf '\000\000' >> invalid
refuse extra-frame
# Ten consecutive universal eliminations followed by implication.
# The fifth argument is unused but must still be an object of sort S.
cat >> base <<'PROOF'
(const batchPred (-> S S S S S S S S S Prop))
(thm batchRule
  (Pi a S b S d S e S unused S f S g S i S j S k S
    (-> (batchPred a b d e f g i j k) (batchPred a b d e f g i j k)))
  (fn a S b S d S e S unused S f S g S i S j S k S h (batchPred a b d e f g i j k) h))
(thm batchUse
  (Pi a S b S d S e S f S g S i S j S k S
    (-> (batchPred a b d e f g i j k) (batchPred a b d e f g i j k)))
  (fn a S b S d S e S f S g S i S j S k S h (batchPred a b d e f g i j k)
    (batchRule a b d e c f g i j k h)))
PROOF
cat > goal <<'GOAL'
(check batchUse (Pi a S b S d S e S f S g S i S j S k S
  (-> (batchPred a b d e f g i j k) (batchPred a b d e f g i j k))))
GOAL
frame base goal > valid
./meta < valid > log
while read -r batch_args; do
    sed "s/batchRule a b d e c f g i j k h/batchRule $batch_args/" base > altered
    frame altered goal > invalid
    refuse "batchRule $batch_args"
    grep -qx batchUse log
done <<'CASES'
a b d e h f g i j k h
a b d e S f g i j k h
a b d e bot f g i j k h
k b d e c f g i j a h
a b d e c f g i j
a b d e c f g i j k
a b d e c f g i j k (ident bot)
a b d e c f g i j k h h
CASES
# Adjacent lambda reductions, including an argument used as a function,
# an unused argument and a free variable below a remaining quantifier.
cat >> base <<'PROOF'
(def groupBeta (-> (-> S S S S S S S S S Prop) S S S S S S S S S Prop)
  (fn f (-> S S S S S S S S S Prop) a S b S d S e S unused S g S i S j S k S
    (Pi z S (f a b d e g i j k z))))
(thm groupResult
  (Pi a S b S d S e S g S i S j S k S
    (-> (Pi z S (batchPred a b d e g i j k z))
        (groupBeta batchPred a b d e c g i j k)))
  (fn a S b S d S e S g S i S j S k S h (Pi z S (batchPred a b d e g i j k z)) h))
PROOF
cat > goal <<'GOAL'
(check groupResult
  (Pi a S b S d S e S g S i S j S k S
    (-> (Pi z S (batchPred a b d e g i j k z))
        (Pi z S (batchPred a b d e g i j k z)))))
GOAL
frame base goal > valid
./meta <valid >log
while read -r beta_args; do
    sed "s/groupBeta batchPred a b d e c g i j k/groupBeta batchPred $beta_args/" base > altered
    if cmp -s base altered; then exit 1; fi
    frame altered goal > invalid
    refuse "groupBeta $beta_args"
    grep -qx groupResult log
done <<'CASES'
b a d e c g i j k
a b d e c g j i k
a b d e c g i k j
k b d e c g i j a
a b d e bot g i j k
a b d e ident g i j k
a b d e c g i j
a b d e c g i j k a
CASES
sed 's/(f a b d e g i j k z)/(f a b d e g i j z z)/' base > altered
frame altered goal > invalid
refuse beta-capture
grep -qx groupResult log
# Keep the derivations and the independent claims. Change one rule in
# the mathematics, checking that the proof really depends on its meaning.
mutate() {
    sed "$2" derivations > altered
    if cmp -s altered derivations; then echo "Ineffective mutation $1" >&2; exit 1; fi
    frame altered claims > invalid
    refuse "$1"
    if [ "$#" -gt 2 ]; then
        grep -Eq "$3" log || { cat log >&2; echo "Unexpected refusal for $1" >&2; exit 1; }
    fi
}
mutate pair 's/(VTwo (VOne x) (VTwo x y))/(VTwo (VOne y) (VTwo y y))/'
mutate proposition 's/(def VProp V (VPower (VOne VEmpty)))/(def VProp V VEmpty)/'
mutate universe 's/(And (y UvZ) (UvMax x y i))/(UvMax x y i)/'
mutate binder 's/(R (s d) y v)/(R d y v)/'
mutate open 's/(BiLe l (BiS BiZ))/(BiLe l (BiS (BiS BiZ)))/'
mutate pi 's/(R g (KPi a b) (KSort (UvIMax i j)))/(R g (KPi a b) (KSort j))/'
mutate application 's/(R g (KApp f x) (KSub b x))/(R g (KApp f x) (KSub b f))/'
mutate beta 's/(E g (KApp (KLam a t) x) (KSub t x))/(E g (KApp (KLam a t) x) (KSub a x))/'
mutate top 's/(u (fn i UvCut r V (h i)) VCdr/(u (fn i UvCut r V (h i)) VCar/'
mutate empty 's/(def KAbsurd KT (KPi (KSort UvZero) KTop))/(def KAbsurd KT (KSort UvZero))/'
mutate beta-argument 's/(W g f (KLam a t)) (I g x a)/(W g f (KLam a t)) (I g x x)/'
mutate recursion 's/(VNGraph z s VEmpty z)/(VNGraph z s VEmpty s)/'
mutate false-body 's/(I g (KApp f x) (KSub b x))/(I g (KApp f x) (KSub b f))/'
mutate sealed 's/(p (KsLiteral VEmpty)) (p x)/(p (KsLiteral VProp)) (p x)/'
mutate constant 's/(R VEmpty VIrrelTy)/(R VProp VIrrelTy)/'
mutate environment 's/(And (T R) (R x a))/(And (T R) (R a x))/'
mutate quotation 's/(BqQuote p a g u result) q/(BqQuote p a g t result) q/'
mutate sort-quotation 's/(fn a (-> BiA UvCut) c BiA (KSort (a c)))/(fn a (-> BiA UvCut) c BiA (KSort UvZero))/'
mutate identity-scope 's/(def MwType KT (KPi MwProp (KPi KTop (KUp KTop))))/(def MwType KT (KPi MwProp (KPi KTop KTop)))/'
mutate identity-guard 's/MwIdentityBy MsSmall D MwSmall/MwIdentityBy MsSmall D MwArchive/'
mutate telescope-index '/^(def Tq3 /s/(KUp (KUp KTop))/(KUp KTop)/'
mutate telescope-sort '/^(def Tq7 /s/(KSort (UvSucc UvZero))/(KSort UvZero)/'
mutate telescope-projection '/^(thm TqExact2$/,/^(thm TqExact3$/s/(VCdrPair t r0 x0)/(VCdrPair t r0 r0)/'
mutate primitive-product '/^(def MbPrimitives /,/^(def MbNumbers /s/(Tq7 U)/(KsLiteral (Ts7 U))/'
mutate empty-domain 's/(OdApp KAbsurd OdP)/(OdApp MbType OdP)/g'
mutate theorem-origin '/^(thm MtOrigin$/,/^(def MtClaim /s/(MnCut base T N n x)/(MnCut base T N n a)/'
mutate name-search '/^(def MnNext /,/^(def MnScan /s/(Not (MnEq m n))/(MnEq m n)/'
mutate query-index 's/(R i n role d x a w t) (R j m r e y b v u)/(R (BiS i) n role d x a w t) (R j m r e y b v u)/'
mutate final-counter 's/(MtExit proofs (BiLt BiZ count))/(MtExit proofs MdTrue)/'
mutate pending '/^(def McPending /s/Prop d))/Prop b))/'
mutate future '/^(def MxStep /,/^(def MxClosed/s/(MxComplete D g read s)/(MxComplete D g read t)/'
mutate stale '/^(def MmSort /,/^(thm MmAdvance/s/(read v z)/(read u z)/'
mutate query-start '/^(def BdStages /,/^(def BdRun /s/MjRequest (BiS r)/MjRequest r/'
mutate query-handle '/^(def BdUse /,/^(def BdLocated /s/(R c e a)/(R b c a)/'
mutate counter-change '/^(def BcAsk /,/^(def BcLoop /s/(MtGate k (BiLt i (BiS i)))/(MtGate k (BiLt i i))/'
mutate substitution '/^(def KxOpening /,/^(def KxClosing /s/(KSub x z)/(KSub z x)/'
mutate argument 's/(open g b y z sub)/(open g b x z sub)/'
mutate parameter 's/(close g v y b cl)/(close g v x b cl)/'
mutate closed-domain '/^(def KxFresh /,/^(def KxOpen /s/(MlClosed a)/(MlClosed b)/'
mutate query-type '/^(thm KxRequest$/,/^(thm KxSelected$/s/(KxProposition D d a s w ty prop)/(KxProposition D d x s w ty prop)/'
mutate archive-sort 's/(level KNil i UvZero zero)/(level KNil UvZero i zero)/'
mutate archive-body 's/(MjCall T flag a x U run)/(MjCall T flag x a U run)/'
mutate seal-level '/^(def MmSealLevel /,/^(def MmSequence/s/(UvSame i UvZero)/(UvSame i i)/'
mutate power 's/(P (VNext i) (ANMul r m))/(P (VNext i) (ANAdd r m))/'
mutate seal-sort 's/(MrReduce (KsLookup T) KNil ty (KSort UvZero))/(MrReduce (KsLookup T) KNil ty ty)/'
mutate ind-level 's/(R (KsLiteral (VNRec VProp)) (RcSyntax UvZero))/(R (KsLiteral (VNRec VProp)) (RcSyntax (UvSucc UvZero)))/'
mutate literal 's/(R (KsLiteral n) (KsLiteral VNat))/(R (KsLiteral n) (KsLiteral VEmpty))/'
mutate spine-break 's/(P x y x y McNo BiZ BiZ)/(P x y root y McNo BiZ BiZ)/'
mutate spine-right 's/(P (SpFun s x) (SpFun s y) u v b i j)/(P (SpFun s x) y u v b i j)/'
mutate spine-expose 's/(expose y z) (R x z)/(expose x z) (R x z)/'
mutate local-index 's/(node Pk2 (word i) McZero)/(node Pk2 (word (BiS i)) McZero)/' PzBoundOk
mutate global-id 's/(node Pk3 id McZero)/(node Pk3 McZero McZero)/' PzCstOk
mutate global-miss 's/(PlGlobal T text i j id a b MdTrue)/(PlGlobal T text i j id a b False)/g' PzResolve
mutate numeral-offset 's/(node Pk9 (word a) (word len)/(node Pk9 (word len) (word a)/' PvJointNum
mutate literal-field 's/(node tag (word v) McZero)/(node tag McZero (word v))/' PvSmallNum
mutate graph-constant 's/(PzCst graph)/(fn id MsWord (graph Pk3 McZero id))/' PwGraphMember
mutate request-proposition '/^(def PqStep /,/^(def PqLoop /s/(MdCall (KsLookup T) d x a w t)/(MdCall (KsLookup T) d x x w t)/' PqAdvance
mutate request-state '/^(def PqAll /,/^(thm PqAppend/s/(d w a)/(d t a)/' PqAppend
mutate joint-annotation '/^(def PjStep /,/^(def PjLoop /s/(d W) a x B/(d W) x a B/' PjAdvance
mutate joint-before-allocation '/^(def PjStep /,/^(def PjLoop /s/(d W a)/(d U a)/' PjAdvance
mutate joint-prior '/^(def PjrTyped /,/^(def PjrChecked /s/(MjPrior base (globals id) a)/(MjPrior base (globals name) a)/' PjrTyping
mutate joint-interpret '/^(thm PjrInterpret$/,/^(thm PjrResult$/s/(KxInterpret th inj sep keys h T x a rank valid/(KxInterpret th inj sep keys h T (globals name) a rank valid/' PjrInterpret
mutate import-mismatch 's/(R (BiS u) (BiS v) (BiS k) False)/(R (BiS u) (BiS v) (BiS k) flag)/' PhCompare
mutate import-link 's/(R link) (R k)/(R head) (R k)/' PhReach
mutate stale-write '/^(thm PtPop$/,/^(thm PtStart$/s/(PlUpdates (BiS u) (PlWrite A u c) B)/(PlUpdates (BiS u) (PlWrite A (BiS u) c) B)/g' PtPop
mutate wrong-stack '/^(thm PtUnique$/,/^  (fn inj /s/(P V) (P T)/(P PlEmpty) (P T)/' PtUnique
mutate wrong-height 's/(PlRows A u V) (PtHit/(PlRows A (BiS u) V) (PtHit/' PtLookupOk
mutate request-arena 's/(P v B used t /(P v B used S /' PtAppend
mutate skip-lookahead 's/(eq (fn pos BiI (D next pos j)) body)/body/' PtCursorRules
mutate joint-request-state 's/(P v B t W D (MjCount count MdTrue)/(P v A t W D (MjCount count MdTrue)/' AjAdvance
mutate joint-request-allocation 's/(PzCst graph id U x W)/(PzCst graph id S x W)/' AjAdvance
mutate joint-request-class 's/(BiEq (tags id) MaFive)/(BiEq (tags id) MaThree)/' AjAdvance
mutate joint-request-id 's/(PlGlobal V s (PfStart h b) (PfEnd b c) id src bit MdTrue)/(PlGlobal V s (PfStart h b) (PfEnd b c) McZero src bit MdTrue)/' AjAdvance
mutate parse-body-against-original-table '/^(def PyRaw /,/^(def PyForm /s/e f B mid V x/e f A mid V x/' PyRead
mutate level-from-tag '/^(def PyProbe /,/^(def PyAny /s/(test ((m V z) Rw1)/(test ((m V z) Rw0)/' PyProbeRead
mutate unchecked-level 's/(McWordEq level McZero)/(McWordEq level level)/' PySortProp
mutate pre-check-seal 's/id a t opaque out$/id a w opaque out/' PyReach
mutate stale-body '/^(thm PyBodyRun$/,$s/(PyMade d V x w)/(PyMade d U x w)/' PyBodyRun
mutate restart-proof-history '/^(def PyRun /,/^(thm PyProject$/s/(PyAdvanceCursor l) B j U/(PyAdvanceCursor l) A j U/' PyProject
mutate joint-body-table 's/JyBodyMode e f B mid U x/JyBodyMode e f A size U x/' JpFrames
mutate joint-body-as-index 's/(MjPush E (encode n) id role (MjSeal role False)/(MjPush E (encode n) x role (MjSeal role False)/' JpStepOk
mutate lifted-body 's/(PoLift S T X A more check)/(PoLift S T A X more check)/' PoVerify
mutate wrong-request-proof 's/(PyProbeProp (KsLookup T) d a U w ty prop)/(PyProbeProp (KsLookup T) d x U w ty prop)/' PtAdvance
mutate plain-already-proved '/^(def PoLoop /,/^(def PoRun /s/MdEmpty PyProofs/MdEmpty MdTrue/' PoProject
mutate plain-provenance '/^(thm PoEvidence$/,/^(thm PoSound$/s/MnProvenance base T N n x/MnProvenance base T N n a/' PoEvidence
mutate plain-event-type '/^(def PoValid /,/^(thm PoInterpret$/s/role x a w t/role a x w t/' PoInterpret
mutate graph-row-payload '/^(def JwAppend /,/^(def JwResult /s/JwDeclWrite word n r k a x/JwDeclWrite word n r k x a/' JwReadback
mutate graph-row-limit '/^(def JwTwoMillion /,/^(thm JwLimit$/s/(PdScale (BiS (BiS BiZ)) a)/(PdScale (BiS BiZ) a)/' JwLimit
mutate graph-flat-address '/^(thm JfWrite$/,/^(thm JfOffset$/s/(let u (at m j)/(let u (at n j)/' JfWrite
mutate graph-flat-values 's/(JfAppend u v word A n D r k a x B E) p/(JfAppend u v word A n D r k x a B E) p/' JgPushRows
mutate graph-retained-tag 's/(JwKeepTag D r G j /(JwKeepTag D r G i /' JgRetain
mutate graph-body-live 's/(McLive W a) (McLive W x) (McPrefix W Y)/(McLive W a) (McLive W a) (McPrefix W Y)/' JgPayloadOk
mutate graph-walk-update '/^(def JwAdvance /,/^(def JwWalk /s/(MaUpdate tag value ty i S U)/(MaUpdate tag value ty i S S)/' JwStep
mutate graph-cut-table 's/(JwStep tag value ty j k D A B after/(JwStep tag value ty j k S A B after/' GvStep
mutate graph-archive-fields 's/(GvCut inj sep tag value ty MaOne/(GvCut inj sep tag ty value MaOne/' GvSplit
mutate graph-replay-state 's/(JgRead inj sep word idx A n D r B E cap flag a x F G d W Y S T/(JgRead inj sep word idx A n D r B E cap flag a x F G d Y Y S T/' GfAdvance
mutate graph-join-index 's/(GvCut inj sep tag val ty j r t H T/(GvCut inj sep tag val ty j j t H T/' GfMerge
mutate graph-query-tag '/^(def GqStep /,/^(def GqLoop /s/(BiEq (JgTags idx A D id) MaFive)/(BiEq (JgTags idx A D id) MaThree)/' GqAdvance
mutate graph-query-type 's/(MjAlso Q (encode name) id (d W a))/(MjAlso Q (encode name) id (d Y a))/' GqAdvance
mutate graph-installed-id 's/(JpInstall L used s b c x (JwId word n r) role)/(JpInstall L used s b c x (JwId word r n) role)/' GdAdvance
mutate graph-joint-order 's/(GfThen R P) V nj both three/(GfThen P R) V nj both three/' GsReplay
mutate graph-joint-signature 's/size U M L first a Z k W second b X used Y c split/size U M L second a Z k W first b X used Y c split/' GsReplay
mutate graph-full-extent 's/base j t globals T Q accepted (left prior answer checked)/base j j globals T Q accepted (left prior answer checked)/' GsSound
mutate graph-final-arena 's/(let value (JgValues (d Y) G) (let ty (JgTypes (d Y) G)/(let value (JgValues (d Y) F) (let ty (JgTypes (d Y) G)/' GsSound
mutate plain-seal-count 's/(P k z slot (BiS p) c Q v/(P k z slot p c Q v/' OuSealStep
mutate plain-request-count 's/(P k z slot p (BiS c) (PoAdd/(P k z slot p c (PoAdd/' OuCheckStep
mutate plain-while-advance 's/(PyBreak j z) (Not (OuLast k count))/(PyBreak j z) (OuLast k count)/' OuNever
mutate plain-exit-count 's/(PyExit False (BiNe p BiZ) (BiNe c BiZ)) g/(PyExit False (BiNe c BiZ) (BiNe p BiZ)) g/' OuMeasured
mutate plain-while-end 's/(BlSkip s z u j) (PyBreak j z) (OuLast k count)/(BlSkip s z u u) (PyBreak j z) (OuLast k count)/' OuMeasured
mutate cert-first-stop '/^(def CeIndex /,/^(def CeVec /s/(P BiZ l MjLibrary)/(P BiZ r MjLibrary)/' CeStep
mutate cert-theorem-increment '/^(def CeThm /,/^(def CeAsk /s/(BiS p) i Q base/p i Q base/' CeEarlyThm
mutate cert-command-gate '/^(def CeAsk /,/^(def CeContinue /s/(BiLt i (BiS i))/(BiLt i i)/' CeEarlyAsk
mutate cert-request-order '/^(def CeAsk /,/^(def CeContinue /s/(MtAdd Q i n role/(MtAdd Q (BiS i) n role/' CeEarlyAsk
mutate cert-request-arena '/^(def CeContinue /,/^(def CeBody /s/size S T N p i Q S/size S T N p i Q base/' CeNextEarly
mutate cert-skip-segment '/^(def CeBody /,/^(def CeDone /s/(P (PyAdvanceSegment seg))/(P seg)/' CeStep
mutate cert-wrong-last '/^(def CeDone /,/^(def CeCycle /s/(OuLast seg count)/(OuLast seg MjLibrary)/' CeFinish
mutate cert-check-exit '/^(def CeDone /,/^(def CeCycle /s/(BiNe i BiZ)/(BiNe p BiZ)/' CeFinish
mutate kernel-marker-order '/^(def KuCall /,/^(def KuPlain /s/word s len l r/word s len r l/' KuSound
mutate kernel-sections '/^(def KuCert /,/^(thm KuMarkers$/s/(PqPlace s (BiS r)/(PqPlace s r/' KuSound
mutate arena-payload-source 's/(McKeep U W tail a /(McKeep U W tail x /' GaChain
mutate arena-payload-prefix 's/(McPrefixes S W Y prefix tail)/(McPrefixes S W S prefix tail)/' GaBack
mutate arena-exit-counter 's/(JaPost F nf G rf Y u A n D r C size S cnt)/(JaPost F nf G rf Y u A n D r C size S BiZ)/' GaEndRun
mutate arena-apply-arg 's/(nodes PaApp h x T y U apply)/(nodes PaApp x h T y U apply)/' GpaStep
mutate arena-arrow-output 's/(nodes BpPi x y U h V make)/(nodes BpPi x y U x V make)/' GpaMore
mutate arena-body-state 's/(nodes m x y U h V make)/(nodes m x y T h V make)/' GpaNamed
mutate arena-key-tag 's/(nodes PnLet x y S a W)/(nodes MaFour x y S a W)/' GpaDispatch
mutate arena-decl-state '/^(def GiDecl /,/^(def GiAsk /s/(JyNext used) W cnt/(JyNext used) S cnt/' GaLastDecl
mutate arena-ask-state '/^(def GiAsk /,/^(def GiEach /s/(PzCst graph id U x W)/(PzCst graph id S x W)/' GaLastAsk
mutate arena-keep 's/(prior earlier keep p (fn origin/(prior earlier tail p (fn origin/' GiBeforeDecl
mutate arena-exit 's/(JaAdvance end) F nf G rf X sizef Z checks next/(JaAdvance end) F nf G rf X sizef S0 checks next/' GiLift
mutate arena-phase 's/(GiLift s idx word cap d Y atom graph MjProof r/(GiLift s idx word cap d Y atom graph MjProof l/' GiPass
mutate arena-old-row 's/(RwPreserved m S U a row write j old)/(RwPreserved m S U a row write a old)/' GaLength
mutate arena-cst-id 's/(PzOld term S (inert id) zero)/(PzOld term S (inert McZero) zero)/' GaGraphCst
mutate arena-external-fields 's/(GaEmit inj sep d m key (PxCst (word Pk3) id (word first) (word count))/(GaEmit inj sep d m key (PxCst (word Pk3) id (word count) (word first))/' GaExternal
mutate arena-pool-order 's/(nodes Pk9 (word a) (word len)/(nodes Pk9 (word len) (word a)/' GaPool
mutate arena-lookup-tag 's/(nodes Pk3 id McZero S x W)/(nodes Pk2 id McZero S x W)/' GaLookup
mutate arena-graph-end 's/(let final (GaFinal s len l r idx/(let final (GaFinal s len l l idx/' GaReplay
mutate arena-graph-start 's/(let actual (GaReplay inj sep s len l r idx/(let actual (GaReplay inj sep s len r l idx/' GaSound
mutate name-joint-offset '/^(def NrWrite3 /,/^(def NrWrite4 /s/(JfPush I (at n Pk2) x G)/(JfPush I (at n MaOne) x G)/' NfThree
mutate name-kernel-flag '/^(def NrWrite4 /,/^(def NrKeep /s/(JfPush J (at n MaThree) flag G)/(JfPush J (at n Pk2) flag G)/' NfFour
mutate name-prior-row '/^(def NrKeep /,/^(def NrFields /s/(BiLt i n)/(BiLe i n)/' NfPrior
mutate name-install-mark '/^(thm NiBit$/,/^(thm NiRetain$/s/(BiEq (idx flag) MaOne)/(BiEq (idx flag) BiZ)/' NiBit
mutate name-install-value 's/(carry Pk2 x keep bound hx)/(carry MaOne x keep bound hx)/' NiPack
mutate name-install-joint 's/(NfThree inj sep at F n (word a) (word b)/(NfThree inj sep at F n (word b) (word a)/' NiJoint
mutate name-backwards '/^(def NrHit /,/^(thm NrPresent$/s/(BiLt id k)/(BiLt k id)/' NrPresent
mutate name-distance-unique '/^(thm NrCancel$/,/^  (fn inj /s/(NrCancelAt a)/(NrCancelAt (BiS a))/' NrCancel
mutate name-stale-height 's/(NrChain at w F n H n G (BiSelf n) keep more)/(NrChain at w F (BiS n) H n G (BiSelf n) keep more)/' NrPop
mutate name-last-hit 's/(NrLast inj M n id hit B/(NrLast inj M n n hit B/' NrLayer
mutate name-slice-start 's/(start (fn l BiI (Q l (idx (G (at n MaOne)))))/(start (fn l BiI (Q l (idx (G (at n BiZ)))))/' NrAdvance
mutate name-bind-distance 's/(bound (BiS d) outer (PdNext BiS/(bound d outer (PdNext BiS/' NrPush
mutate name-decl-value 's/(free role (BiSelf (BiS n)) flag)/(free False (BiSelf (BiS n)) flag)/' NrDeclare
mutate name-physical-decl 's/(NrDeclare inj sep test small idx at w s F n A V a b x role H view step)/(NrDeclare inj sep test small idx at w s F n A V b a x role H view step)/' NpDeclareOk
mutate name-physical-bind 's/(NrPush inj sep test small idx at w s F g n A V a b x role H view step)/(NrPush inj sep test small idx at w s F n n A V a b x role H view step)/' NpPushOk
mutate name-physical-pop 's/(NrPop inj sep test small idx at w s F g n A V H B view updates keep)/(NrPop inj sep test small idx at w s F g n A V F B view updates keep)/' NpBackOk
mutate name-local-index '/^(thm NlLocal$/,/^  (fn inj /s/(PlLocal V t i j d)/(PlLocal V t i j (BiS d))/' NlLocal
mutate name-global-slot '/^(thm NlGlobal$/,/^  (fn inj /s/(at id Pk2)/(at id MaOne)/' NlGlobal
mutate name-global-role '/^(thm NlGlobal$/,/^  (fn inj /s/(MdWrite role)/(MdWrite False)/' NlGlobal
mutate name-miss-found '/^(thm NlMiss$/,/^  (fn inj /s/McZero False False False/McZero False False MdTrue/' NlMiss
mutate name-frame-compose '/^(def NpSequence /,/^(def NpScope /s/(R H k C G m B)/(R F k C G m B)/' NpThen
mutate name-frame-table '/^(def NpScope /,/^(def NpCalls /s/(PlWrite A n /(PlWrite A next /' NpUnder
mutate name-frame-pop '/^(def NpScope /,/^(def NpCalls /s/(PtDrop (fn i BiI i) k m)/(PtDrop (fn i BiI i) n m)/' NpUnder
mutate name-frame-extent '/^(thm NpFrame$/,/^  (fn inj /s/(NrKeep at w F n G)/(NrKeep at w F (BiS n) G)/' NpFrame
mutate names-local-depth 's/(NsUseBound local outer t i j name A n V S x U d rows/(NsUseBound local outer t i j name A n V S x U id rows/' NsSmallBound
mutate names-global-payload '/^(thm NsJointOuter$/,/^(thm NsInside$/s/U value role rows found call/U x role rows found call/' NsJointOuter
mutate names-bit-position 's/(keep id MaThree lt (BiSelf MaFour))/(keep id Pk2 lt (BiSelf MaThree))/' NsFlag
mutate names-check-post 's/(NsSmallCheckRead idx at G id value read p/(NsSmallCheckRead idx at F id value read p/' NsSmallTheorem
mutate names-joint-lookup 's/(NsJointResult inj sep idx at F s s i j n id/(NsJointResult inj sep idx at G s s i j n id/' NsJointTheorem
mutate names-joint-miss 's/(NlMiss inj sep PlJointTest False idx at MaThree s F n n A V s i j view/(NlMiss inj sep PlJointTest False idx at MaThree s F n n A V s j i view/' NsJointAbsent
mutate names-scan-index '/^(def NqSmallBranch /,/^(thm NqSmallScan$/s/(local d S x U)/(local id S x U)/' NqSmallScan
mutate names-scan-outer '/^(def NqJointBranch /,/^(thm NqJointScan$/s/(outer value S x U)/(outer x S x U)/' NqJointScan
mutate names-handle-map '/^(thm NqSmallResolve$/,/^(thm NqJointResolve$/s/(PkLookup (PzGlobals N (d base))/(PkLookup (PzGlobals N (d U))/' NqSmallResolve
mutate names-joint-shadow '/^(thm NqJointResolve$/,$s/(PzGlobalMap key word)) L name/(PzGlobalMap key word)) PaEmpty name/' NqJointResolve
mutate name-decl-fresh '/^(thm NcSmallFresh$/,/^  (fn inj /s/(MdAbsent N name)/(MdAbsent MdEmpty name)/' NcSmallFresh
mutate name-joint-fresh '/^(thm NcJointFresh$/,/^  (fn inj /s/(BnSlice s i j name)/(BnSlice s j i name)/' NcJointFresh
mutate name-decl-post '/^(thm NcSmallCheck$/,/^  (fn inj /s/(NsSmallCheck idx at G id value)/(NsSmallCheck idx at F id value)/' NcSmallCheck
mutate name-joint-role '/^(thm NcJointCheck$/,/^  (fn inj /s/(N name value r (MdWrite r)) p/(N name value r (MdWrite r)) r p/' NcJointCheck
mutate name-balance-count '/^(def NbScope /,/^(def NbCalls /s/(R H next G k)/(R H n G k)/' NbUnder
mutate name-balance-table '/^(thm NbLift$/,/^        A)/s/(PlWrite C i (NrBind test s a b))/(PlWrite C next (NrBind test s a b))/' NbLift
mutate name-global-spelling 's/(NtDeclare put test s G k A V N a b name x role H next/(NtDeclare put test s G k A V N b a name x role H next/' NtGlobalLift
mutate name-live-scope '/^(thm NtLift$/,/^(thm NtSmallObserve$/s/(c V) N (PaPush L name)/(c V) N L/' NtLift
mutate names-observe-context '/^(thm NtSmallObserve$/,/^(thm NtJointObserve$/s/(use A V N L trace/(use A V N PaEmpty trace/' NtSmallObserve
mutate names-observe-query '/^(thm NtJointObserve$/,/^(thm NtSmallRequests$/s/N L t i j name id S x U inert/N L t j i name id S x U inert/' NtJointObserve
mutate names-check-index 's/id G m B value f0 f1 trace ni slice found ne calls field/n G m B value f0 f1 trace ni slice found ne calls field/' NtSmallRequests
mutate names-joint-call 's/(NbLift put PlJointTest s F n G m A balance/(NbLift put PlJointTest s G n G m A balance/' NtJointRequests
mutate name-length-column '/^(def NyReads /,/^(def NySafe /s/(BiLt j w)/(BiLe j w)/' NyRead
mutate name-length-growth '/^(def NyChange /,/^(thm NyAppend$/s/(PdPlus len w after)/(PdPlus len (BiS w) after)/' NyStep
mutate name-storage-drop '/^(def NyShrink /,/^(def NyHistory /s/(R len m)/(R (BiS len) m)/' NyCountDown
mutate name-storage-size '/^(thm NyCapacity$/,/^  (fn inj /s/(BiLt (at i j) len)/(BiLt (at i j) n)/' NyCapacity
mutate name-storage-sentinel '/^(thm NySmallBounds$/,/^  (fn inj /s/(BiNe id n)/(BiEq id n)/' NySmallBounds
mutate name-storage-index '/^(thm NyJointBounds$/,/^  (fn inj /s/(at id col)/(at n col)/' NyJointBounds
mutate name-vector-width '/^(def NvSmall /,/^(def NvJoint /s/len MaFour after/len MaThree after/' NvSmallOk
mutate name-vector-input '/^(def NvJoint /,/^(def NvGood /s/(NwJoint word at F len n/(NwJoint word at F after n/' NvJointOk
mutate name-nesting-input '/^(def NvScope /,/^(def NvBalanced /s/(R H mid next G after k)/(R H len next G after k)/' NvUnder
mutate name-nesting-output '/^(thm NvErase$/,/^  (fn op /s/(NyHistory at w after m)/(NyHistory at w len m)/' NvErase
mutate names-combined-size '/^(thm NxSmallCombined$/,/^(def NxJointQueries /s/(NyCapacity inj sep at MaFour len n stride/(NyCapacity inj sep at MaFour n n stride/' NxSmallCombined
mutate names-combined-hit '/^(thm NxJointCombined$/,$s/(NxJointField at F len n g id/(NxJointField at F len n g n/' NxJointCombined
mutate name-prefix-coherent '/^(thm NvPrefixOk$/,/^(def NvCurrent /s/(NvAdvance op put at w G before k a b x role H after next good lengths write out/(NvAdvance op put at w G before k a b x role H before next good lengths write out/' NvPrefixOk
mutate name-path-return 's/(NvErase op put at w G before k H after m good lengths calls out/(NvErase op put at w G before k H before m good lengths calls out/' NvPathOk
mutate name-saved-index '/^(def NvSaved /,/^(thm NvSafeIndex$/s/(at id j) after/(at m j) after/' NvSafeIndex
mutate name-selected-value '/^(thm NvSmallSelected$/,/^  (fn inj /s/(NsSmallCheck idx at G id value)/(NsSmallCheck idx at F id value)/' NvSmallSelected
mutate name-selected-output '/^(thm NvJointSelected$/,/^  (fn inj /s/(NsJointCheck at G id value)/(NsJointCheck at F id value)/' NvJointSelected
mutate name-selected-size '/^(thm NvJointSelected$/,/^  (fn inj /s/(NvSaved at MaThree len n after m id)/(NvSaved at MaThree len n len m id)/' NvJointSelected
mutate name-growth-length '/^(thm NvGrow$/,/^  (fn op /s/(BiLe len after)/(BiLe after len)/' NvGrow
mutate name-preserve-overreach '/^(thm NvPreserve$/,/^  (fn inj /s/(NrKeep at w F n G)/(NrKeep at w F (BiS n) G)/' NvPreserve
mutate name-stable-row '/^(def NvFieldsSafe /,/^(thm NvUnchanged$/s/(G (at i j))/(G (at n j))/' NvUnchanged
mutate name-stable-read '/^(thm NvStable$/,/^  (fn inj /s/(BiLt (at i j) after)/(BiLt (at i j) m)/' NvStable
mutate reader-prefix-counter 's/(top F len n prefix)/(top F n n prefix)/' NeEnter
mutate reader-return-count 's/(skip F len g n H after m (prior/(skip F len g n H after n (prior/' NeReturn
mutate reader-word-limit 's/(PtNatural inj sep z nat a (BiTrans a b z le bz))/(PtNatural inj sep z nat b (BiTrans a b z le bz))/' NeWord
mutate reader-witness-table 's/(give A V N L B track)/(give A V N L A track)/' NeWitness
mutate reader-chain-table 's/(second B V N L returned p/(second A V N L returned p/' NeChain
mutate reader-binder-pop 's/G after v r raw run pop/G after v v raw run pop/' NeUnder
mutate reader-atom-needle '/^(def NeSmallLookup /,/^(thm NeSmallLookupOk$/s/(NsSmallFind idx at F s s i j n id)/(NsSmallFind idx at F s s i i n id)/' NeSmallLookupOk
mutate reader-atom-counter '/^(def NeJointLookup /,/^(thm NeJointLookupOk$/s/(NqJointBranch at F n g id/(NqJointBranch at F n n id/' NeJointLookupOk
mutate reader-loop-length '/^(def NeLoopStep /,/^(def NeArgs /s/(P (BiS n) b y H mid v U/(P (BiS n) b y H len v U/' NeArgument
mutate reader-loop-head '/^(def NeApply /,/^(def NeSpine /s/(NeArgs s z node R d BiZ b x H mid v T/(NeArgs s z node R d BiZ b x F mid v T/' NeApplication
mutate reader-active-child '/^(def NeMore /,/^(def NeNamedArm /s/BpTail f j K inner count T/BpTail f j K inner v T/' NeArrow
mutate reader-return-length '/^(def NeNamedArm /,/^(def NeRules /s/h G after r V/h G mid r V/' NeBinder
mutate reader-entry-count '/^(thm NeCount$/,/^  (fn op /s/(PtEnter u)/u/' NeCount
mutate reader-leaf-active '/^(thm NeLeaf$/,/^(thm NeKeyword$/s/(bridge s a j n F g u A V S x T view read)/(bridge s a j n F g g A V S x T view read)/' NeLeaf
mutate reader-keyword-table '/^(thm NeKeyword$/,/^(thm NeTail$/s/(rule d i k f h a b n tag e j A u S x B v T/(rule d i k f h a b n tag e j A u S x A v T/' NeKeyword
mutate reader-tail-cursor '/^(thm NeTail$/,$s/(rule d i k e j A u S x B v T entry value skip close)/(rule d i k e e A u S x B v T entry value skip close)/' NeTail
mutate reader-argument-count 's/(step t i fnval D l W/(step (BiS t) i fnval D l W/' NeReindex
mutate reader-binder-resume 's/d m i k a b n e f next resume j A u S x B v T y C w U r h V/d m i k a b n e f next f j A u S x B v T y C w U r h V/' NeIntro
mutate reader-replay-depth '/^(thm NeReplay$/,/^  (fn inj /s/          d m i j F len/          (BiS d) m i j F len/' NeReplay
mutate reader-result-sync '/^(def NeSolved /,/^(thm NeVector$/s/(NpTrack put test s F g u A V N L)/(NpTrack put test s G g u A V N L)/' NeSolve
mutate reader-result-decode '/^(def NeSolved /,/^(thm NeVector$/s/(D U x)/(D S x)/' NeSolve
mutate reader-compact-bit '/^(thm NeCompactResult$/,/^(thm NeGraphResult$/s/(NpSmallWrites inj sep word idx at f0 f1)/(NpSmallWrites inj sep word idx at f1 f0)/' NeCompactResult
mutate reader-graph-array 's/(NeGraphOk inj sep idx at D memory key word sorts pool table arity levels)/(NeGraphOk inj sep idx at D memory key word levels pool table arity sorts)/' NeGraphResult
mutate reader-start-depth '/^(thm NeStart$/,/^(thm NeView$/s/(NeAt op put test s F BiZ BiZ A/(NeAt op put test s F BiZ MaOne A/' NeStart
mutate reader-top-length 's/(NeBack op put test s F len n A V N G after v B here/(NeBack op put test s F len n A V N G len v B here/' NeTop
mutate reader-install-count '/^(thm NeDeclare$/,/^(thm NeSmallInstall$/s/(NtDeclare put test s F n A V N a b name x role G next/(NtDeclare put test s F n A V N a b name x role G n/' NeDeclare
mutate reader-install-offset '/^(thm NeSmallInstall$/,/^(thm NeJointInstall$/s/(PyLo a b) (PyHi a b)/(PyLo a b) (PyLo a b)/' NeSmallInstall
mutate reader-install-id '/^(thm NeJointInstall$/,$s/(JyIndex x id)/(JyIndex id x)/' NeJointInstall
mutate reader-request-old-slot '/^(thm NeSmallRequest$/,/^(thm NeJointRequest$/s/(NsSmallCheck idx at G id value)/(NsSmallCheck idx at F id value)/' NeSmallRequest
mutate reader-request-stale-table '/^(thm NeJointRequest$/,$s/(use B role rows hit typed eq keep end)/(use A role rows hit typed eq keep end)/' NeJointRequest
mutate reader-small-probe '/^(def NeSmallRaw /,/^(thm NeSmallParses$/s/(raw V) node/(raw U) node/' NeSmallCommand
mutate reader-small-install '/^(def NeSmallRaw /,/^(thm NeSmallParses$/s/at J jlen used (PyLo/at H hlen used (PyLo/' NeSmallCommand
mutate reader-joint-body '/^(def NeJointRaw /,/^(thm NeJointCommand$/s/JyBodyMode e f H mid count U/JyBodyMode e f F mid count U/' NeJointCommand
mutate reader-joint-id '/^(def NeJointRaw /,/^(thm NeJointCommand$/s/(JyIndex x id)/(JyIndex x x)/' NeJointCommand
mutate reader-state-count '/^(def NgTrack /,/^(thm NgStart$/s/(R u A n D r C size S cnt)/(R u A n D r C size S size)/' NgStart
mutate reader-decl-id '/^(def NgDecl /,/^(thm NgDeclStep$/s/(JwId word n r)/(JwId word r n)/' NgDeclStep
mutate reader-decl-count '/^(def NgDecl /,/^(thm NgDeclStep$/s/G after next W cnt/G after used W cnt/' NgDeclStep
mutate reader-ask-row '/^(def NgAsk /,/^(thm NgAskStep$/s/(NsJointCheck at G row id)/(NsJointCheck at G size id)/' NgAskStep
mutate reader-ask-tag '/^(def NgAsk /,/^(thm NgAskStep$/s/(BiEq (JgTags idx A D id) MaFive)/(BiEq (JgTags idx A D id) MaThree)/' NgAskStep
mutate reader-ask-count '/^(def NgAsk /,/^(thm NgAskStep$/s/G after used W (BiS cnt)/G after used W cnt/' NgAskStep
mutate reader-segment-reset '/^(def NgEach /,/^(def NgRefines /s/G after v W checks) p/G BiZ v W checks) p/' NgSegment
mutate reader-boundary '/^(def NgFor /,/^(def NgRun /s/MjProof r/MjProof l/' NgSegments
mutate reader-initial-size '/^(def NgRun /,/^(thm NgExit$/s/H BiZ JaUsed/H len JaUsed/' NgReplay
mutate reader-sound-stride '/^(thm NgSound$/,/^  (fn th /s/(JfStride at MaThree)/(JfStride at MaFour)/' NgSound
mutate reader-sound-request '/^(thm NgSound$/,/^  (fn th /s/(PjLocated s (BiS r) len/(PjLocated s (BiS l) len/' NgSound
mutate reader-memory-neighbor '/^(def NwVDifferent /,/^(def NwVWrite /s/(out i)/(out pos)/' NwVUpdate
mutate reader-memory-live '/^(thm NwVPush$/,/^(thm NwVAssign$/s/(NwVWrite F len len x G (BiS len))/(NwVWrite F len len x G len)/' NwVPush
mutate reader-memory-copy '/^(thm NwVReserve$/,/^  (fn buf /s/(moved i)/(moved len)/' NwVReserve
mutate reader-memory-overwrite '/^(def NwVReplace /,/^(def NwVCellOk /s/(NwVWrite F len i x G len)/(NwVWrite F len i x G (BiS len))/' NwVSet
mutate reader-memory-field '/^(def NwVFour /,/^(def NwVBlock /s/flag G) p/x G) p/' NwVQuad
mutate reader-memory-append '/^(def NwVBranch /,/^(thm NwVBranchOk$/s/(BiEq stop after)/(BiEq len after)/' NwVBranchOk
mutate reader-memory-triple '/^(thm NwVJoint$/,/^  (fn inj /s/(word b) (word c)/(word b) (word b)/' NwVJoint
mutate reader-memory-flag '/^(thm NwVSmall$/,/^  (fn inj /s/(NwSmallRole word role flag)/(NwSmallRole word role x)/' NwVSmall
mutate reader-compact-one '/^(thm NoTurns$/,/^  (fn inj /s/(JwFits word idx MaOne)/(JwFits word idx BiZ)/' NoTurns
mutate reader-probe-handle '/^(def NoQuery /,/^(thm NoCheck$/s/(NsSmallCheck idx at G id x)/(NsSmallCheck idx at G id a)/' NoCheck
mutate reader-probe-state '/^(def NoQuery /,/^(thm NoCheck$/s/(MdCall (KsLookup T) d x a w t)/(MdCall (KsLookup T) d x a U t)/' NoCheck
mutate reader-probe-bit '/^(thm NoCheck$/,$s/(give h b c e U (MdWrite role) ty V/(give h b c e U MdTrue ty V/' NoCheck
mutate reader-claim-value '/^(thm NuClaim$/,/^  (fn th /s/(McSame a KAbsurd)/(McSame x KAbsurd)/' NuClaim
mutate reader-log-state '/^(def NuSafe /,/^(thm NuEach$/s/(d w a)/(d S a)/' NuEach
mutate reader-log-count '/^(def NuRequests /,/^(thm NuCertSafe$/s/(Q i n role e x a w t)/(Q i n role e x a t w)/' NuCertSafe
mutate reader-plain-table '/^(def NoDefine /,/^(def NoSeal /s/(KsInsert T (d w x) (d w a))/(KsInsert T (d w a) (d w x))/' NoTrackDefine
mutate reader-plain-opaque '/^(def NoSeal /,/^(def NoAsk /s/(PyValue x opaque)/(PyValue opaque x)/' NoTrackSeal
mutate reader-plain-checks '/^(def NoAsk /,/^(def NoWhile /s/(P p (BiS c) v G after used t T)/(P p c v G after used t T)/' NoTrackCheck
mutate reader-plain-empty '/^(def NoWhile /,/^(def NoRun /s/F BiZ PyUsed/F MaOne PyUsed/' NoReplay
mutate reader-plain-log '/^(thm NoReplay$/,/^  (fn inj /s/T N proofs count log/T N count proofs log/' NoReplay
mutate reader-cert-definition '/^(def NcDef /,/^(def NcThm /s/(P v G after next t/(P v G len next t/' NcDefStep
mutate reader-cert-opaque '/^(def NcThm /,/^(def NcAsk /s/(PyValue x opaque) MdTrue/(PyValue x opaque) False/' NcThmStep
mutate reader-cert-base '/^(def NcAsk /,/^(def NcContinue /s/(raw base)/(raw S)/' NcAskStep
mutate reader-cert-cursor '/^(def NcContinue /,/^(def NcBody /s/(PyAdvanceCursor j)/(PyAdvanceCursor u)/' NcNextStep
mutate reader-cert-ends '/^(def NcRun /,/^(def NcTrack /s/(PyDispatch MdTrue s len count l r)/(PyDispatch MdTrue s len count r l)/' NcReplay
mutate reader-cert-initial '/^(def NcCycle /,/^(def NcRun /s/PyCursor F BiZ PyUsed/PyCursor F len PyUsed/' NcReplay
mutate reader-cert-log '/^(thm NcReplay$/,/^  (fn inj /s/base first T N count Q/base first T N BiZ Q/' NcReplay
mutate reader-entry-flag '/^(def NuCall /,/^(def NuPlain /s/(Not mode)/mode/' NuSound
mutate reader-entry-plain '/^(def NuPlain /,/^(def NuCert /s/(BfNone input len)/(BfNone input used)/' NuSound
mutate reader-entry-request '/^(def NuCert /,/^(thm NuSound$/s/(BfExact input len l r)/(BfExact input len r l)/' NuSound
mutate reader-entry-source '/^(thm NuSound$/,/^  (fn th /s/(EcBytes input s len)/(EcBytes input s cap)/' NuSound
mutate reader-entry-proof '/^(thm NuSound$/,/^  (fn th /s/(EcAbsent second)/(EcAbsent first)/' NuSound
mutate host-copy '/^(def HvCopy /,/^(type HvReady /s/(moved i)/(moved n)/' HvReadyAfter
mutate host-write '/^(def HvWrite /,/^(type HvCont /s/(C pos)/(C size)/' HvStored
mutate host-overflow '/^(def HvReserve /,/^(thm HvReadyAfter$/s/(BiLt n max)/(BiLe n max)/' HvReadyAfter
mutate host-new-size '/^(def HvGrow /,/^(def HvReserve /s/(HvPick (BiS n)/(HvPick n/' HvReadyAfter
mutate host-read-error '/^(def HiInput /,/^(thm HiError$/s/(HcEnd err)/(HcEnd eof)/' HiError
mutate host-end '/^(def HiChar /,/^(def HiInput /s/(BiEq i len)/(BiEq i BiZ)/' HiByte
mutate host-eof '/^(thm HiEOF$/,/^  (fn input /s/(BiEq i len)/(BiEq i BiZ)/' HiEOF
mutate host-fail '/^(def HiFail /,/^(def HiLoop /s/(BiEq code MaOne)/(BiEq code BiZ)/' HiRefuse
mutate host-start '/^(def HkLoop /,/^(thm HkDrain$/s/code BiZ B BiZ BiZ/code BiZ B BiZ MaOne/' HkDrain
mutate host-return '/^(def HkReturn /,/^(def HkLoop /s/(BiNe code BiZ)/(BiNe code MaOne)/' HkDrain
mutate host-mode '/^(def HkSelect /,/^(def HkPass /s/(arm MdTrue)/(arm False)/' HkDispatch
mutate host-second '/^(def HkGate /,/^(def HkSelect /s/HmSecond argc m other b/HmSecond argc m other a/' HkSecond
mutate host-argc '/^(thm HkSound$/,/^  (fn th /s/(BiLe argc Pk1)/(BiLe argc BiZ)/' HkSound
mutate host-bytes '/^(thm HkSound$/,/^  (fn th /s/(EcBytes input s len)/(EcBytes input s cap)/' HkSound
mutate host-argv '/^(thm HkSound$/,/^  (fn th /s/(HkArgs argc n arg)/(HkArgs argc n other)/' HkSound
mutate loader-copy '/^(def IlCopy /,/^(type IlReady /s/(moved j)/(moved n)/' IlReadyAfter
mutate loader-cap '/^(def IlReserve /,/^(thm IlReadyAfter$/s/(BiLt n max)/(BiLe n max)/' IlReadyAfter
mutate loader-offset '/^(def IlStore /,/^(thm IlStored$/s/(B (IaAt n))/(B size)/' IlStored
mutate loader-join '/^(thm IlJoin$/,/^  (fn d /s/(IaLoad d m key flag s u)/(IaLoad d m key flag u s)/' IlJoin
mutate loader-retain '/^(thm IlRetain$/,/^  (fn inj /s/(McLive t x)/(McLive t McZero)/' IlRetain
mutate loader-decode '/^(def IlParse /,/^(def IlTree /s/LtCursor j F/BiZ z F/' IlRead
mutate loader-meaning '/^(def IlKind /,/^(thm IlLevel$/s/(KsMember h x (KSort i))/(KsMember h x x)/' IlTyped
mutate loader-infer '/^(def IlCall /,/^(def IlResult /s/MmInfer D KNil d a/MmInfer D KNil d b/' IlRegistered
mutate loader-sort '/^(def IlCall /,/^(def IlResult /s/((m W top) Rw0)/((m W top) Rw1)/' IlRegistered
mutate loader-start '/^(def IlBatch /,/^(def IlR1 /s/start A0 BiZ BiZ/start A0 Pk1 BiZ/' IlEleven
mutate loader-order '/^(def IlBatch /,/^(def IlR1 /s/op IlLit7 /op IlLit8 /' IlEleven
mutate loader-omit '/^(def IlBatch /,/^(def IlR1 /s/(op IlLit11 .* c11) p/MdTrue p/' IlEleven
mutate loader-stale '/^(def IlBatch /,/^(def IlR1 /s/S10 A10 Pk10/S10 A9 Pk10/' IlEleven
mutate loader-access '/^(def IlAccess /,/^(thm IlSelect$/s/IlFound IlR11 i t/IlFound IlR11 BiZ t/' IlSelect
mutate loader-entry '/^(thm IhSplit$/,/^  (fn inj /s/(IhWith P run)/run/' IhSplit
mutate loader-result '/^(thm IlSound$/,/^  (fn th /s/(IlTable h d init A)/(IlTable h d base A)/' IlSound
mutate signature-id '/^(def Is6 /,/^(def Is7 /s/P Pk6 IlLit6/P Pk5 IlLit6/' IsPosition
mutate signature-value '/^(def Is10 /,/^(def Is11 /s/VPLast/VPFirst/' IsPosition
mutate signature-row '/^(thm IsSelected$/,/^  (fn th /s/(KsMember h c a)/(KsMember h c c)/' IsSelected
mutate signature-grammar '/^(def IsAgreement /,/^(thm IsResolved$/s/(McSame a y)/(McSame a a)/' IsResolved
mutate signature-byte '/^(def IbWval /,/^(def IbWpack /s/IlByte Pk118/IlByte Pk117/' IbInspect
mutate signature-space '/^(def IbSpace /,/^(def IbParen /s/IlByte BlSpace/IlByte BlOpen/' IbInspect
mutate signature-anon '/^(def IbAnon /s/(IbLift (E k))/(E k)/' IbInspect
mutate signature-spine '/^(def IbApply /,/^(def IbBind /s/KApp x y/KApp y x/' IbInspect
mutate signature-binder '/^(def IbAddQ /,/^(def IbAddx /s/IbHere/(up IbKQ)/' IbInspect
mutate signature-parse '/^(def IbParses /,/^(def IbGrammar /s/(McSame a y)/(McSame y y)/' IbAgreement
mutate prefix-future '/^(def IpAccess /,/^(def IpPart /s/IlLookup A n/IlLookup A (BiS n)/' IpRead
mutate prefix-state '/^(def IpAccess /,/^(def IpPart /s/IlCell h d W/IlCell h d S/' IpRead
mutate prefix-premise '/^(def IpAssisted /,/^(thm IpSequence$/s/IpAccess h d m key flag S A n/IpAccess h d m key flag S B n/' IpSequence
mutate prefix-grammar '/^(thm IpDuring$/,/^  (fn inj /s/(IbGrammar (KsType h))/MdTrue/' IpDuring
mutate prefix-return '/^(thm IpEntry$/,/^  (fn th /s/(IpStartup h d m key flag word idx at init A)/MdTrue/' IpEntry
mutate invert-arg '/^(thm IxArgsMap$/,/^(def IxKey /s/(sub (BiS d) L BiZ u v a child)/(sub (BiS d) L BiZ u v h child)/' IxArgsMap
mutate invert-context '/^(def IxNamed /,/^(def IxCases /s/(PaPush L n)/L/' IxPull
mutate invert-step '/^(thm IxUnroll$/,/^  (fn s /s/(IxView s z K A)/(IxView s z K (fn L PaCtx n MdName x KT False))/' IxUnroll
mutate invert-atom-arm '/^(def IxAtomArm /,/^(def IxKeyArm /s/(A L n x)/(A L BnNil x)/' IxOrdinary
mutate invert-gap '/^(thm IzGap$/,/^  (fn inj /s/(BiEq (BiS i) k)/(BiEq i k)/' IzGap
mutate invert-stop '/^(thm IwEnd$/,/^  (fn inj /s/(BlEnd s z j BlDelimiter)/(BlEnd s z j BlVisible)/' IwEnd
mutate invert-byte-mark '/^(thm Iy45 /s/IyLetter Pk45/IyLetter BlMark/' Iy45
mutate invert-byte-pair '/^(thm IyDiff /s/BiNe BlOpen BlClose/BiNe BlOpen BlOpen/' IyDiff
mutate invert-snoc '/^(def ItSnoc /s/(w (IlByte c t))/(IlByte c (w t))/' ItAdd
mutate invert-name '/^(thm ItMake /s/IbWmkPair PkMake/IbWmkPair PkProd/' ItMake
mutate invert-keyword '/^(thm ItArrow /s/IbWArrow PkArrow/IbWArrow PkPi/' ItArrow
mutate invert-consume '/^(thm ItAccept$/,/^  (fn s /s/(BiEq (BiS k) j)/(BiEq k j)/' ItAccept
mutate invert-token '/^(def ItScan /,/^(def ItToken /s/(BiEq j b)/(BiEq i b)/' ItScanned
mutate invert-leaf '/^(thm ItAtom$/,/^  (fn sep /s/(A L n x)/(A PaEmpty n x)/' ItAtom
mutate invert-split '/^(def IrPair /,/^(thm IrJoin$/s/(E s z (BiS k) j)/(E s z k j)/' IrJoin
mutate invert-group '/^(def IrWrap /,/^(thm IrGroup$/s/(BiEq (BiS b) j)/(BiEq b j)/' IrGroup
mutate invert-read '/^(def ImRead /,/^(def ImBare /s/(McSame x y)/(McSame x KTop)/' ImAtom
mutate invert-pi '/^(thm IkPi$/,/^  (fn inj /s/(BiEq BpPi tag)/(BiEq BpLam tag)/' IkPi
mutate invert-lift '/^(thm IvWeaken$/,/^  (fn L /s/(KUp x)/x/' IvWeaken
mutate invert-number '/^(thm IvRead$/,/^  (fn inj /s/(BiLt Pk64 c)/(BiLt Pk48 c)/' IvRead
mutate invert-index '/^(thm IvRead$/,/^  (fn inj /s/(McSame x y)/(McSame KTop y)/' IvRead
mutate invert-anon '/^(thm IeAnon$/,/^  (fn inj /s/(PaPush L BnNil)/L/' IeAnon
mutate invert-rebind '/^(thm IeAddA$/,/^  (fn inj /s/(IeName IeCA)/(IeName IeCB)/' IeAddA
mutate invert-shadow '/^(thm IeAddh$/,/^  (fn inj /s/(IbAddh E)/(IbAddu E)/' IeAddh
mutate invert-slot '/^(thm Iex$/,/^  (fn E /s/IbKx/IbKy/' Iex
mutate interpret-sorts '/^(thm IfType$/,/^  (fn inj /s/(KSort (UvSucc UvZero))/(KSort UvZero)/' IfType
mutate interpret-constant '/^(thm IfCodes$/,/^(thm IfRows$/s/IfD13 IfD7 prod/IfD13 IfD7 make/' IfCodes
mutate interpret-atoms '/^(def IgLeaves /,/^(thm IgAtoms$/s/(IbVar IbKA IbWA)/(IbVar IbKB IbWA)/' IgAtoms
mutate interpret-next '/^(def IoPiUse /,/^(def IoArrowUse /s/(PaPush L n)/L/' IoPi
mutate interpret-end '/^(thm IqFinal$/,/^  (fn inj /s/(IqTail A L x)/(IqArrow A L x)/' IqFinal
mutate interpret-arrow '/^(thm IqMore$/,/^  (fn inj /s/(PaPush L BnNil)/L/' IqMore
mutate interpret-args '/^(thm IjStop$/,/^  (fn inj /s/(BiEq (BiS j) e)/(BiEq j e)/' IjStop
mutate interpret-order '/^(thm IjApply$/,/^  (fn inj /s/(KApp x y)/(KApp y x)/' IjApply
mutate interpret-open '/^(thm IuEnter$/,/^  (fn inj /s/(BiEq l (BiS v))/(BiEq l v)/' IuEnter
mutate interpret-frame '/^(def IuResult /,/^(def IuInner /s/(BiEq (BiS j) e)/(BiEq j e)/' IuOut
mutate interpret-head '/^(thm IuOther$/,/^  (fn s /s/(ImHead s z i j)/(ImHead s z j i)/' IuOther
mutate interpret-mode '/^(thm IuBodyRead$/,/^  (fn s /s/(ImRead A L m x/(ImRead A L BiZ x/' IuBodyRead
mutate interpret-scope '/^(thm IqForm$/,/^  (fn inj /s/(IbArrow a b)/(IbArrow b a)/' IqForm
mutate interpret-spine '/^(thm IjForm$/,/^  (fn inj /s/(IbApply a b)/(IbApply b a)/' IjForm
mutate interpret-key '/^(thm IuIntro$/,/^  (fn inj /s/(IbIntro name a)/(IbIntro IbWPi a)/' IuIntro
mutate grammar-next '/^(def InBody /,/^(def InNamed /s/(BpNext s z BpPi i next)/(BpNext s z BpLam i next)/' InLast
mutate grammar-domain '/^(def InPrefix /,/^(thm InDomain$/s/(PsSyntax s z PkKey A (BiS d) L BiZ b u t)/(PsSyntax s z PkKey A (BiS d) L BiZ a u t)/' InDomain
mutate grammar-binder '/^(thm IgBind$/,/^  (fn inj /s/(IbBind name put a b)/(IbBind name put b a)/' IgBind
mutate grammar-form '/^(thm IgPi$/,/^  (fn inj /s/IbIntro IbWPi/IbIntro IbWArrow/' IgPi
mutate grammar-slot '/^(thm IgRules$/,/^(thm IgGrammar$/s/(IeAddx inj sep keys)/(IeAddy inj sep keys)/' IgRules
mutate grammar-tree '/^(thm IgAgreement$/,/^  (fn inj /s/(IsAgreement U)/(IsAgreement VEmpty)/' IgAgreement
mutate grammar-state '/^(def IgPrefix /,/^(thm IgDuring$/s/(d W v)/(d S v)/' IgDuring
mutate grammar-reachable '/^(def IgFull /,/^(thm IgResolved$/s/(MrReach (MbSmall (KsType h)) T)/MdTrue/' IgResolved
mutate grammar-stored '/^(def IgFull /,/^(thm IgResolved$/s/(KsMember h c (d S v))/(KsMember h c c)/' IgResolved
mutate grammar-callback '/^(thm IgSound$/,/^  (fn th /s/(IgStartup h d m key flag word idx at init A)/MdTrue/' IgSound
mutate grammar-preserve '/^(thm IgAccess$/,/^  (fn h /s/(McPrefix S W)/(McPrefix W S)/' IgAccess
mutate grammar-future '/^(thm IgBatch$/,/^(def IgStartup /s/(read S10 A10 Pk10 a)/(read S10 A10 Pk11 a)/' IgBatch
mutate decoded-select '/^(thm IcUnique$/,/^  (fn inj /s/(PkCodesAt U tag x b)/(PkCodesAt U tag Pk1 b)/' IcUnique
mutate decoded-id '/^(thm IdCode$/,/^  (fn inj /s/(word x)/(word i)/g' IdCode
mutate decoded-zero '/^(def IcFields /,/^(thm IcCompact$/s/(r Rw2) McZero/(r Rw2) (word x)/' IcCompact
mutate decoded-input '/^(thm IcDecoded$/,/^  (fn inj /s/(d S t)/(d S v)/' IcDecoded
mutate decoded-result '/^(thm IcDeclared$/,/^  (fn inj /s/(d S v)/(d S t)/' IcDeclared
mutate decoded-prefix '/^(def IcReady /,/^(thm IcLater$/s/(McPrefix S W)/(McPrefix W S)/' IcLater
mutate decoded-callback '/^(thm IcEntry$/,/^  (fn th /s/(IcRun h d m key flag word idx at init A run)/run/' IcEntry
mutate decoded-missing-store '/^(def IcPut /,/^(def IcWrite /s/(r Rw5) v (r Rw7)/(r Rw5) (r Rw6) (r Rw7)/' IcMemo
mutate decoded-reversed-row '/^(thm IcOpen$/,/^(thm IcInfer$/s/(MbInfer D (d S t) (d S v) hit)/(MbInfer D (d S v) (d S t) hit)/' IcOpen
mutate decoded-post '/^(def IcClaim /,/^(thm IcResolved$/s/(d U v)/(d U t)/g' IcResolved
mutate decoded-reach '/^(thm IcSynth$/,/^  (fn th /s/(MrReach (MbSmall (KsType h)) T)/MdTrue/' IcSynth
mutate decoded-upper '/^(thm IcFixed$/,/^(def IcGrew /s/(rule Pk10 b11)/(rule Pk9 b10)/' IcFixed
mutate decoded-growth '/^(def IcGrew /,/^(thm IcNode$/s/(McPrefix B S)/(McPrefix S B)/' IcNode
mutate decoded-hit '/^(thm IcCreated$/,/^(thm IcEmitted$/s/RwGateAt RwSGate k a McZero McZero/RwGateAt RwSGate k a a McZero/' IcCreated
mutate decoded-payload '/^(thm IcAppend$/,/^(thm IcCreated$/s/(RwSStore k a McZero McZero loose/(RwSStore k k McZero McZero loose/' IcAppend
mutate decoded-slot '/^(def IcSelection /,/^(thm IcDirect$/s/(IcAnswer h d S t (A i))/(IcAnswer h d S t (A x))/' IcDirect
mutate decoded-store '/^(def IcAfter /,/^(def IcSelection /s/(IcWrite m S U t v)/(IcWrite m S U v t)/' IcDirect
mutate finite-offset '/^(thm FaSix$/,/^(thm FaValid$/s/(PdPlus base Pk6 pos)/(PdPlus base Pk5 pos)/' FaSix
mutate finite-width '/^(thm FaValid$/,/^  (fn n /s/(JfValid IaEight n Pk6)/(JfValid Pk6 n Pk6)/' FaValid
mutate finite-changed '/^(def FvStore /,/^(def FvSlice /s/(McWordEq (G pos) v)/(McWordEq (F pos) v)/' FvFinite
mutate finite-apart '/^(def FvRest /,/^(def FvUpdate /s/(JwApart i n j Pk6)/(JwApart i n j Pk5)/' FvFinite
mutate finite-packed '/^(def FwPack /,/^(def FwRow /s/(F Pk5) (F Pk6)/(F Pk6) (F Pk5)/' FwSame
mutate finite-link '/^(thm FwSix$/,/^  (fn F /s/(McWordEq (F Pk7) (G Pk7))/(McWordEq (F Pk7) v)/' FwSix
mutate finite-across '/^(thm FvKeep$/,/^  (fn at /s/(BiNe i n)/(BiEq i n)/' FvKeep
mutate finite-row '/^(thm FvWrite$/,/^  (fn inj /s/(IcWrite m S U (addr n) v)/(IcWrite m S U (addr N) v)/' FvWrite
mutate finite-handle '/^(def FvAddr /,/^(def FvView /s/(word (at i BiZ))/(word (at i Pk1))/' FvPointer
mutate finite-decoder '/^(thm FvEdit$/,/^  (fn inj /s/(PdPlus (idx t) Pk6 pos)/(PdPlus (idx v) Pk6 pos)/' FvEdit
mutate finite-vector '/^(def FvAfter /,/^(thm FvTransfer$/s/(FvStore F (at N BiZ) pos v G)/(FvStore F (at N BiZ) pos t G)/' FvTransfer
mutate finite-return '/^(thm FvDirect$/,/^  (fn th /s/(FvAfter h d m key flag word idx S t (A i))/(FvAfter h d m key flag word idx S t (A x))/' FvDirect
mutate early-reversed '/^(thm FhCached$/,/^(thm FhCell$/s/(McTypeLookup S t v ptr)/(McTypeLookup S v t ptr)/' FhCached
mutate early-test '/^(thm FhPointer$/,/^  (fn m /s/(PdPlus (idx t) Pk6 p)/(PdPlus (idx t) Pk5 p)/' FhPointer
mutate early-reload '/^(thm FhPointer$/,/^  (fn m /s/(PdPlus (idx t) Pk6 q)/(PdPlus (idx t) Pk7 q)/' FhPointer
mutate early-nonzero '/^(thm FhPointer$/,/^  (fn m /s/(Not (McWordEq (F p) McZero))/(McWordEq (F p) McZero)/' FhPointer
mutate early-result '/^(thm FhPointer$/,/^  (fn m /s/(McWordEq (F q) v)/(McWordEq (F q) t)/' FhPointer
mutate early-reachable '/^(def FhResult /,/^(thm FhReturn$/s/(MmReach (KsLookup T) KNil d S)/(McDecode d S)/' FhReturn
mutate again-state '/^(thm FhStable$/,/^(thm FhAgain$/s/(PnStable d S reach)/(PnStable d B reach)/' FhStable
mutate again-transport '/^(thm FhRepeat$/,/^(thm FhReload$/s/(same valid known)/known/' FhRepeat
mutate again-stale '/^(thm FhReload$/,/^  (fn m /s/(McWordEq (G p) v)/(McWordEq (F p) v)/' FhReload
mutate again-guard '/^(thm FhAgain$/,/^  (fn h /s/(Not (McWordEq v McZero))/(Not (McWordEq t McZero))/' FhAgain
mutate again-result '/^(def FhBoth /,/^(thm FhThen$/s/(McWordEq (G q) v)/(McWordEq (G q) t)/' FhThen
mutate backing-offset '/^(thm FsPlus$/,/^  (fn a /s/(PdPlus a Pk6/(PdPlus a Pk5/' FsPlus
mutate backing-max '/^(thm FsGuards$/,/^  (fn inj /s/(BiLe Pk6 /(BiLe Pk7 /' FsGuards
mutate backing-room '/^(thm FsGuards$/,/^  (fn inj /s/(BiLe a room)/(BiLe room a)/' FsGuards
mutate backing-read '/^(thm FsRead$/,/^  (fn out /s/(BiLt pos len)/(BiLe pos len)/' FsRead
mutate backing-frame '/^(thm FsStore$/,/^  (fn buf /s/(NwVDifferent buf len pos out)//' FsStore
mutate backing-write '/^(thm FsStore$/,/^  (fn buf /s/(McWordEq (out pos) v)/(McWordEq (buf pos) v)/' FsStore
mutate backing-codec '/^(def FsSafe /,/^(thm FsBounds$/s/(JwFits word idx (FsSix a))/(JwFits word idx len)/' FsBounds
mutate backing-view '/^(def FsAccess /,/^(thm FsAccessFrom$/s/(NwVView out len G)/(NwVView buf len G)/' FsAccessFrom
mutate backing-result '/^(def FsAccess /,/^(thm FsAccessFrom$/s/(IcClaim h d T U U t (out pos))/(IcClaim h d T U U t (buf pos))/' FsAccessFrom
mutate backing-base '/^(thm FsDirect$/,/^  (fn th /s/(FsAccess h d m key flag word idx S t (A i))/(FsAccess h d m key flag word idx S t (A x))/' FsDirect
mutate synth-loose '/^(thm FgCell$/,/^  (fn m /s/(m S t Rw3)/(m S t Rw2)/' FgCell
mutate synth-fuel '/^(thm FgSpend$/,/^  (fn inj /s/(BiLt after b)/(BiLt b after)/' FgSpend
mutate synth-alias '/^(def FgAssign /,/^(thm FgAssigned$/s/(word pos)/(word i)/g' FgAssigned
mutate synth-rules 's/(NwVRead rules Pk11 A j view bound)/(NwVRead A Pk11 rules j view bound)/' FgRule
mutate synth-operand '/^(thm FgOperands$/,/^  (fn m /s/(buf (idx t)) (word tag)/(buf (idx t)) (word x)/' FgOperands
mutate synth-closed '/^(thm FgEntered$/,/^  (fn inj /s/(m S t Rw3)/(m S t Rw6)/' FgEntered
mutate synth-slot '/^(thm FgReadMemo$/,/^  (fn m /s/(m S t Rw6)/(m S t Rw5)/' FgReadMemo
mutate synth-miss '/^(thm FgMiss$/,/^  (fn m /s/(buf (FsSix (idx t)))/(buf (idx t))/' FgMiss
mutate synth-overlap '/^(def FgThird /,/^(thm FgKeep$/s/(BiS (BiS (BiS a)))/(FsSix a)/' FgKeep
mutate synth-pair '/^(thm FgPairCost$/,/^  (fn inj /s/(BiEq b (BiS (BiS end)))/(BiEq b (BiS end))/' FgPairCost
mutate primitive-post '/^(def FgImage /,/^(def FgStored /s/(NwVView out (at N BiZ) G)/(NwVView out (at N BiZ) out)/' FgStore
mutate primitive-code '/^(thm FgIndex$/,/^(thm FgHit$/s/(let raw (buf (BiS a))/(let raw (buf a)/' FgIndex
mutate primitive-hit '/^(thm FgHit$/,/^  (fn h /s/(McSyntax (McRow S t)) //' FgHit
mutate primitive-charge '/^(thm FgRecheck$/,/^  (fn inj /s/(BiEq b (BiS (BiS end)))/(BiEq b (BiS end))/' FgRecheck
mutate primitive-first '/^(def FgBegin /,/^(thm FgBeginOk$/s/(FgThird a)/(BiS (FgThird a))/' FgBeginOk
mutate primitive-output '/^(def FgBranches /,/^(def FgCall /s/(P (rules j) W)/(P t W)/' FgRun
mutate primitive-initial '/^(thm FgWrite$/,/^  (fn inj /s/(buf (FsSix (idx t)))/(out (FsSix (idx t)))/' FgWrite
mutate primitive-closure '/^(thm FgFill$/,/^  (fn inj /s/(buf (FgThird (idx (rules j))))/(buf (FgThird (idx t)))/' FgFill
mutate primitive-state '/^(def FgVerdict /,/^(thm FgFirst$/s/(IcClaim h d T S U t v)/(IcClaim h d T S S t v)/' FgRun
mutate primitive-handle '/^(thm FgPrimitive$/,/^  (fn th /s/(FgVerdict h d T m S t depth b mid v U)/(FgVerdict h d T m S v depth b mid t U)/' FgPrimitive
mutate execution-cache '/^(thm FgFreshCell$/,/^  (fn d /s/(Not (McLive B t))/(McLive B t)/' FgFreshCell
mutate execution-priority '/^(thm FgPriority$/,/^  (fn inj /s/(word Pk1)/(word Pk13)/' FgPriority
mutate execution-offset '/^(thm FgSumSix$/,/^  (fn inj /s/(FsSix a)/(FgThird a)/' FgSumSix
mutate execution-read '/^(def FzRest /,/^(def FzExec /s/(PdPlus a Pk6 r)/(PdPlus a Pk5 r)/' FzRestored
mutate execution-sealed '/^(def FzRest /,/^(def FzExec /s/(word (BiS Pk11))/(word Pk13)/' FzRestored
mutate execution-return '/^(def FzRest /,/^(def FzExec /s/(P z W)/(P t W)/' FzRestored
mutate execution-debit '/^(def FzExec /,/^(thm FzRestored$/s/(PdPlus mid LuCharge b)/(PdPlus b LuCharge mid)/' FzReduce
mutate execution-state '/^(thm FzPrimitive$/,/^  (fn th /s/(FgVerdict h d T m S t depth b mid v U)/(FgVerdict h d T m S t depth b mid v S)/' FzPrimitive
mutate execution-store '/^(def FzStore /,/^(thm FzForced$/s/(post out U)/(post out S)/' FzForced
mutate execution-miss '/^(thm FzFresh$/,/^  (fn th /s/(McWordEq (buf (FsSix (idx t))) McZero)/(McWordEq (buf (idx t)) McZero)/' FzFresh
mutate heap-step '/^(thm FbSeparate$/,/^  (fn inj /s/(ptr (BiS k)) (BiS (ptr k))/(ptr (BiS k)) (ptr k)/' FbSeparate
mutate heap-old '/^(thm FbLoad$/,/^(thm FbFrame$/s/(FbSlice ptr next len out)/(FbSlice ptr heap len out)/' FbLoad
mutate heap-index '/^(thm FbFrame$/,/^  (fn ptr /s/(BiNe (ptr i) (ptr pos))/(BiNe i pos)/' FbFrame
mutate heap-neighbor '/^(thm FbNeighbor$/,/^  (fn ptr /s/(BiNe (ptr i) addr)/(BiNe i addr)/' FbNeighbor
mutate heap-target '/^(thm FbAssign$/,/^  (fn inj /s/(JfPush heap (ptr pos) v next)/(JfPush heap pos v next)/' FbAssign
mutate heap-rules '/^(thm FbEdit$/,/^  (fn inj /s/(FbAt rp next)/(FbAt ptr next)/' FbEdit
mutate heap-store '/^(def FbTail /,/^(thm FbReturn$/s/(JfPush heap (ptr q) z next)/(JfPush heap (ptr c) z next)/' FbReturn
mutate heap-view '/^(def FbTail /,/^(thm FbReturn$/s/(post (FbAt ptr next) U)/(post (FbAt ptr heap) U)/' FbReturn
mutate heap-load '/^(def FbDispatch /,/^(def FbAfter /s/(heap (rp j))/(heap (ptr j))/' FbBranches
mutate heap-reuse '/^(def FbAfter /,/^(thm FbBranches$/s/(P (heap (ptr r)) S)/(P (heap (ptr a)) S)/' FbBranches
mutate heap-budget '/^(def FbRun /,/^(thm FbTrace$/s/(BiLe b max)/(BiLe mid max)/' FbTrace
mutate heap-fresh '/^(thm FbFresh$/,/^  (fn th /s/(NwVView (FbAt rp heap) Pk11 A)/(NwVView (FbAt ptr heap) Pk11 A)/' FbFresh
mutate instruction-test '/^(thm CxCompare$/,/^  (fn inj /s/(Not (BiLt b a))/(Not (BiLt a b))/' CxCompare
mutate instruction-depth '/^(thm CxLimit /,/^(thm CxEleven /s/(BiNat FgLimit)/(BiNat (BiS FgLimit))/' CxLimit
mutate instruction-diff '/^(def CxDiff /,/^(thm CxSubtract$/s/(D (BiS m) (BiS n) r)/(D m (BiS n) r)/' CxSubtract
mutate instruction-match '/^(def CxPut /,/^(thm CxReadNow$/s/(pick i q z (heap i))/(pick i q (heap i) z)/' CxReadNow
mutate instruction-other '/^(def CxPut /,/^(thm CxReadNow$/s/(heap i)/(heap q)/' CxReadOther
mutate instruction-none '/^(def CxNone /,/^(def CxTrap /s/(no h b)/trap/' CxGuardNone
mutate instruction-read '/^(def CxGet /,/^(def CxSet /s/(BiLt i len)/(BiLe i len)/' CxGetPast
mutate instruction-sub '/^(def CxSub /,/^(def CxOk /s/(BiLe x max)/(BiLe y max)/' CxSubMax
mutate instruction-underflow '/^(thm CxSubUnderflow$/,/^(thm CxSubReject$/s/(Not (BiLe y x))/(Not (BiLe x y))/' CxSubUnderflow
mutate instruction-add '/^(thm CxOkAdd$/,/^  (fn max /s/(BiLe x room)/(BiLe x max)/' CxOkAdd
mutate instruction-reverse '/^(thm CxOkSub$/,/^  (fn max /s/(PdPlus z y x)/(PdPlus x y z)/' CxOkSub
mutate instruction-delta '/^(thm CxMinus$/,/^  (fn max /s/(PdPlus z y x)/(PdPlus y z x)/' CxMinus
mutate operation-fields '/^(def CpFields /,/^(def CpMemo /s/(choose k x)/(choose k y)/' CxFields
mutate operation-second '/^(def CpFields /,/^(def CpMemo /s/(CxGet ptr len s /(CxGet ptr len a /' CxFields
mutate operation-test '/^(def CpTags /,/^(def CpFields /s/ arm other)/ other arm)/' CxTags
mutate operation-reload '/^(def CpMemo /,/^(def CpGuard /s/(CxGet ptr len r CxSome)/(CxGet ptr len p CxSome)/' CxMemo
mutate operation-debit '/^(def CxPay /,/^(type CxArith /s/(body h n)/(body h b)/' CxEnter
mutate operation-set '/^(def CpTail /,/^(def CpRule /s/(CxSet pick ptr q z/(CxSet pick ptr c z/' CxTail
mutate operation-budget '/^(thm CxExecuted$/,/^  (fn inj /s/max depth b mid/max depth mid b/' CxExecuted
mutate operation-output '/^(thm CxFresh$/,/^  (fn th /s/(CxExit next mid v)/(CxExit next mid t)/' CxFresh
mutate operation-limit '/^(thm CxBoundaryExample$/,/^(thm CxOkRule$/s/(BiEq b BiZ)/(BiEq b Pk1)/' CxBoundaryExample
mutate operation-last '/^(thm CxLastRule$/,/^  (fn inj /s/(rp Pk10)/(rp Pk11)/' CxLastRule
mutate forward-offset '/^(thm CyThree$/,/^  (fn len /s/(BiLt (FgThird a) len)/(BiLt len (FgThird a))/' CyThree
mutate forward-fuel '/^(thm CxGo$/,/^  (fn inj /s/(BiLe (BiS n) max)/(BiLe n max)/' CxGo
mutate forward-probe '/^(thm CyProbe$/,/^  (fn inj /s/(ok h n (h (ptr (FsSix a))))/(ok h n (h (ptr a)))/' CyProbe
mutate forward-fields '/^(thm CxFetch$/,/^  (fn inj /s/(h (ptr (BiS a)))/(h (ptr a))/' CxFetch
mutate forward-index '/^(thm CxSelect$/,/^  (fn inj /s/(BiEq (idx x) (BiS j))/(BiEq (idx x) j)/' CxSelect
mutate forward-write '/^(def CyStore /,/^(thm CyReturn$/s/(ptr (FsSix a))/(ptr (FgThird a))/' CyReturn
mutate forward-warm '/^(thm CyWarm$/,/^  (fn inj /s/(CxExit h n z)/(CxExit h (BiS n) z)/' CyWarm
mutate forward-tag '/^(def CyInput /,/^(thm CyCold$/s/(McWordEq (h (ptr a)) (word Pk13))/(McWordEq (h (ptr a)) (word Pk3))/' CyCold
mutate forward-round '/^(thm CyRound$/,/^  (fn inj /s/(CxOk code next /(CxOk code h /' CyRound
mutate forward-typed '/^(thm CyTyped$/,/^  (fn th /s/(IcClaim h d T (view heap) (view next) t v)/(IcClaim h d T (view heap) (view next) v t)/' CyTyped
mutate interned-image '/^(thm CyPrimitive$/,/^  (fn th /s/(FbAt ptr next)/(FbAt ptr heap)/' CyPrimitive
mutate interned-cache '/^(thm CyPrimitive$/,/^  (fn th /s/(ptr (FsSix (idx t)))/(ptr (FgThird (idx t)))/' CyPrimitive
mutate interned-slot '/^(thm CyArgument$/,/^  (fn inj /s/(idx (buf (BiS (idx t)))) (BiS i)/(idx (buf (BiS (idx t)))) i/' CyArgument
mutate interned-loose '/^(thm CyLoose$/,/^  (fn m /s/(m S t Rw3)/(m S t Rw6)/' CyLoose
mutate interned-live '/^(thm CyFit$/,/^  (fn inj /s/(CyRoom (at N BiZ) room (idx t))/(CyRoom (at N BiZ) room (BiS (idx t)))/' CyFit
mutate interned-storage '/^(thm CyPrepared$/,/^  (fn inj /s/(FbAt rp heap)/(FbAt ptr heap)/' CyPrepared
mutate interned-result '/^(thm CyReuse$/,/^  (fn th /s/(heap (rp j))/(heap (ptr j))/' CyReuse
mutate interned-registration '/^(thm CyRegistered$/,/^  (fn th /s/(IlLookup A Pk11 Pk13 x j (A j))/(IlLookup A Pk11 Pk13 x j (A x))/' CyRegistered
mutate interned-return '/^(thm CyHit$/,/^  (fn inj /s/(CxExit heap n z)/(CxExit heap n t)/' CyHit
mutate interned-reach '/^(thm CyHit$/,/^  (fn inj /s/(MmReach (KsLookup T) KNil d S)/MdTrue/' CyHit
mutate resumed-frame '/^(thm CyResume$/,/^(thm CyStored$/s/range view backing nat bound/range view old nat bound/' CyResume
mutate resumed-value '/^(thm CyStored$/,/^  (fn h /s/(IcClaim h d T U U t v)/(IcClaim h d T U U t t)/' CyStored
mutate resumed-apart '/^(thm CyPersist$/,/^  (fn inj /s/(FbApart ptr (at N BiZ) rp Pk11)/MdTrue/' CyPersist
mutate resumed-table '/^(thm CyBoth$/,/^  (fn th /s/(FbAt rp next)/(FbAt ptr next)/' CyBoth
mutate resumed-heap '/^(thm CyBoth$/,/^  (fn th /s/(CxExit next n v)/(CxExit heap n v)/' CyBoth
mutate decoder-child '/^(thm DzView$/,/^(thm DzViewAt$/s/(agree b f /(agree r c /' DzView
mutate decoder-prefix '/^(thm DzViewAt$/,/^(def DzClosed /s/(McKeyKeep S U prefix x live/(McKeyKeep S U prefix McZero live/' DzViewAt
mutate decoder-earlier '/^(thm DzOlder$/,/^  (fn S /s/(McExtend S U)/(McPrefix S U)/' DzOlder
mutate decoder-zero '/^(thm DzReached$/,/^  (fn d /s/(McOlder S (McRow S McZero))/(McLive S McZero)/' DzReached
mutate decoder-unroll '/^(def DzLift /,/^(def DzBuilt /s/(McRow s x)/(McRow s McZero)/' DzKeep
mutate decoder-grow '/^(thm DzAdvance$/,/^  (fn d /s/(McDecode (DzLift d) U)/(McDecode d U)/' DzAdvance
mutate decoder-restrict '/^(thm DzRestrict$/,/^  (fn d /s/(McPrefix S U)/(McPrefix U S)/' DzRestrict
mutate decoder-domain '/^(thm DzRewrite$/,/^  (fn d /s/(IcDomain S U)/MdTrue/' DzRewrite
mutate decoder-open-edge '/^(def DzChain /,/^(thm DzStart$/s/(McExtend s u)/(McPrefix s u)/' DzStart
mutate decoder-constant '/^(thm DzConstruct$/,/^(thm DzComplete$/s/(use (DzLift d) (DzMore d built)/(use d built/' DzConstruct
mutate decoder-sentinel '/^(thm DzInitialSeed$/,/^  (fn inj /s/(PzInert (key McZero McZero McZero McZero))/MdTrue/' DzInitialSeed
mutate decoder-unique '/^(thm DzUnique$/,/^  (fn d /s/(McDecode e S)/(McDecode d S)/' DzUnique
mutate decoder-emit '/^(thm DzEmitted$/,/^  (fn inj /s/(RwView m (RwCompact key) S)/(RwView m (RwArchive key) S)/' DzEmitted
mutate memory-mask '/^(thm DzFlat$/,/^  (fn pick /s/(CxPut pick F pos v)/(CxPut pick F len v)/' DzFlat
mutate memory-column '/^(thm DzSlice$/,/^(type DzRaw /s/(field Pk7 b7)/(field Pk6 b6)/' DzSlice
mutate memory-link '/^(def DzRow /,/^(def DzMemory /s/(buf (BiS (FsSix a)))/(buf (FsSix a))/' DzPacked
mutate memory-base '/^(def DzMemory /,/^(thm DzPacked$/s/(idx t)/(BiS (idx t))/' DzPacked
mutate memory-type '/^(def DzFields /,/^(def DzRange /s/(r Pk6)/(r Pk5)/' DzHandles
mutate memory-key '/^(def DzFields /,/^(def DzRange /s/(r Pk1) (r Pk2)/(r Pk2) (r Pk1)/' DzHandles
mutate memory-old '/^(thm DzBuffer$/,/^  (fn pick /s/(NwVView out len G)/(NwVView buf len G)/' DzBuffer
mutate memory-store '/^(thm DzDecodeWrite$/,/^  (fn inj /s/(FsSix (idx t))/(FgThird (idx t))/' DzDecodeWrite
mutate memory-output '/^(thm DzImage$/,/^  (fn inj /s/(DzRange raw key flag word at N out U)/(DzRange raw key flag word at N buf U)/' DzImage
mutate memory-state '/^(thm DzHeap$/,/^  (fn inj /s/(view next)/(view heap)/' DzHeap
mutate preserve-origin '/^(thm DzOrigin$/,/^  (fn d /s/(PnReach d S)/(McDecode d S)/' DzOrigin
mutate preserve-mask '/^(thm DzMask$/,/^(def DzBounds /s/(use (CxPut pick F n (buf n))/(use (CxPut pick F (BiS n) (buf n))/' DzMask
mutate preserve-frame '/^(thm DzFrame$/,/^  (fn inj /s/(RwMemos m Rw5 Rw6 flag S)/(RwMemos m Rw6 Rw5 flag S)/' DzFrame
mutate preserve-next '/^(thm DzPushed$/,/^  (fn inj /s/(JfPush heap (ptr pos) v next)/(JfPush heap (ptr pos) v heap)/' DzPushed
mutate preserve-target '/^(thm DzReturn$/,/^  (fn inj /s/(ptr (FsSix a))/(ptr a)/' DzReturn
mutate preserve-hit '/^(thm DzInvariant$/,/^(thm DzPrepare$/s/(H heap)/(H next)/' DzInvariant
mutate preserve-fuel '/^(thm DzInvariant$/,/^(thm DzPrepare$/s/f other h fuel next mid v H/f other h b next mid v H/' DzInvariant
mutate preserve-emitted '/^(thm DzPrepare$/,/^  (fn inj /s/(PzInert (McRow S McZero))/(PzInert (McRow S t))/' DzPrepare
mutate preserve-input '/^(thm DzPreserve$/,/^  (fn inj /s/(DzPre d m key S t)/(DzPre d m key S McZero)/' DzPreserve
mutate discharged-ready '/^(thm DzPrimitive$/,/^  (fn th /s/(FgReady (KsLookup T) d (view heap) t/(FgReady (KsLookup T) d (view heap) McZero/' DzPrimitive
mutate discharged-type '/^(thm DzPrimitive$/,/^  (fn th /s/(IcClaim h d T (view heap) (view next) t v)/(IcClaim h d T (view heap) (view next) v t)/' DzPrimitive
mutate discharged-later '/^(thm DzResolved$/,/^  (fn h /s/room out S U t v/room out S S t v/' DzResolved
mutate discharged-store '/^(thm DzBoth$/,/^  (fn th /s/(CyStore pick ptr (idx t) heap v)/(CyStore pick ptr (idx t) heap t)/' DzBoth
mutate discharged-hit '/^(thm DzBoth$/,/^  (fn th /s/(CxOk code next (BiS n)/(CxOk code heap (BiS n)/' DzBoth
mutate selected-live '/^(thm DzLoadLive$/,/^(thm DzStartKey$/s/(prior y (back y hit))/(prior y hit)/' DzLoadLive
mutate selected-key '/^(thm DzStartKey$/,/^  (fn inj /s/(McRow init McZero)/(McRow init a)/' DzStartKey
mutate selected-rule '/^(thm DzRegistered$/,/^  (fn h /s/(McLive init (A BiZ))/(McLive init (A Pk11))/' DzRegistered
mutate selected-source '/^(thm DzSource$/,/^  (fn th /s/(McRow S McZero)/(McRow S t)/' DzSource
mutate selected-equal '/^(thm DzTransport$/,/^  (fn h /s/(DzAgree d e S S)/(DzAgree d d S S)/' DzTransport
mutate selected-memos '/^(thm DzAccess$/,/^(thm DzSelect$/s/reach read domain pre post before after write/reach read domain pre post before before write/' DzAccess
mutate selected-decode '/^(thm DzSelect$/,/^  (fn th /s/(DzBuilt e)/(DzBuilt d)/' DzSelect
mutate computed-decoder '/^(thm DzComputed$/,/^  (fn th /s/(DzTwice h e T/(DzTwice h d T/' DzComputed
mutate computed-slot '/^(thm DzComputed$/,/^  (fn th /s/(heap (rp j))/(heap (rp x))/' DzComputed
mutate computed-address '/^(thm DzComputed$/,/^  (fn th /s/(CyStore pick ptr (idx t) heap v)/(CyStore pick ptr (idx v) heap v)/' DzComputed
mutate computed-reload '/^(thm DzComputed$/,/^  (fn th /s/(CxOk code next (BiS n)/(CxOk code heap (BiS n)/' DzComputed
mutate observed-budget '/^(thm DzTrace$/,/^  (fn inj /s/(FgCost FgLimit depth b mid)/(FgCost FgLimit depth mid b)/' DzTrace
mutate observed-blank '/^(thm DzBlank$/,/^  (fn d /s/(m S t Rw6)/(m S t Rw2)/' DzBlank
mutate observed-stale '/^(thm DzCold$/,/^(thm DzObserved$/s/(out (FsSix a)) stored/(buf (FsSix a)) stored/' DzCold
mutate observed-return '/^(thm DzObserved$/,/^  (fn th /s/(McWordEq v (A j))/(McWordEq t (A j))/' DzObserved
mutate observed-source '/^(thm DzObserved$/,/^  (fn th /s/(DzAgree d e S S)/(DzAgree d e U U)/' DzObserved
mutate observed-replay '/^(thm DzObserved$/,/^  (fn th /s/(IcClaim h e T U U t v)/(IcClaim h e T U U v t)/' DzObserved
# Keep the terms intact and change a required semantic conclusion.
change_conclusion() {
    sed "$2" claims > altered-goal
    if cmp -s altered-goal claims; then echo "Ineffective mutation $1" >&2; exit 1; fi
    frame derivations altered-goal > invalid
    refuse "$1"
    grep -Eq "$1" log || { cat log >&2; echo "Unexpected refusal for $1" >&2; exit 1; }
}
change_conclusion ZkInitial '/^(check ZkInitial$/,/^(/s/(P origin)/(P (CxPut pick origin slot McZero))/'
change_conclusion ZkChange '/^(check ZkChange$/,/^(/s/(reach G)/(reach h)/'
change_conclusion ZkIncr '/^(check ZkIncr$/,/^(/s/(reach H)/(reach h)/'
change_conclusion ZkIssue '/^(check ZkIssue$/,/^(/s/(bare (word i) x y h b G c v)/(bare (word i) y x h b G c v)/'
change_conclusion ZkClosed '/^(check ZkClosed$/,/^(/s/(ZbInputs view word slot h k x y)/(ZbInputs view word slot G k x y)/'
change_conclusion ZkHistory '/^(check ZkHistory$/,/^(/s/(Q origin)/(Q H)/'
change_conclusion ZkLift '/^(check ZkLift$/,/^(/s/(capacity F) limit cutoff max F b safe addr rows ok)/(capacity G) limit cutoff max F b safe addr rows ok)/'
change_conclusion ZkContracts '/^(check ZkContracts$/,/^(/s/ZiStable safe node slot/ZiStable safe node L/'
change_conclusion ZkCounter '/^(check ZkCounter$/,/^(/s/CxExit A b (A slot)/CxExit A b (h slot)/'
change_conclusion ZkSlot '/^(check ZkSlot$/,/^(/s/(safe A) (keep h A)/(safe h) (keep h A)/'
change_conclusion ZkFive '/^(check ZkFive$/,/^(/s/PdPlus a Pk5 (FxFive a)/PdPlus a Pk1 (FxFive a)/'
change_conclusion ZkRooms '/^(check ZkRooms$/,/^(/s/(view next)/(view h)/'
change_conclusion ZkReserve '/^(check ZkReserve$/,/^(/s/(BiLe n limit)/(BiLe limit n)/'
change_conclusion ZkFill '/^(check ZkFill$/,/^(/s/(P i n B)/(P i BiZ B)/'
change_conclusion ZkVectors '/^(check ZkVectors$/,/^(/s/IaReserve L limit L/IaReserve L limit IaEight/'
change_conclusion ZkOrigin '/^(check ZkOrigin$/,/^(/s/BiLt j IaEight/BiLt j Pk1/'
change_conclusion ZkOrigin '/^(check ZkOrigin$/,/^(/s/(word (D Pk1))/(word (D Pk2))/'
change_conclusion ZkSeed '/^(check ZkSeed$/,/^(/s/IaInit L ceiling bc bn B dc dn D/IaInit L ceiling dc bn B bc dn D/'
change_conclusion ZkSound '/^(check ZkSound$/,/^(/s/(I KNil term ty)/(I KNil ty term)/'
change_conclusion ZlInject '/^(check ZlInject$/,/^(/s/(P n) (P m)/(P m) (P n)/'
change_conclusion ZlLength '/^(check ZlLength$/,/^(/s/(P (BiS n))/(P n)/'
change_conclusion ZlNatural '/^(check ZlNatural$/,/^(/s/(BiEq (A i) (B i))/(BiEq (A i) (A i))/'
change_conclusion ZlAddress '/^(check ZlAddress$/,/^(/s/(BiLe (BiS i) end)/(BiLe (BiS end) i)/'
change_conclusion ZlLayout '/^(check ZlLayout$/,/^(/s/(P (addr U i))/(P (addr F i))/'
change_conclusion ZlFirst '/^(check ZlFirst$/,/^(/s/(P (BiS BiZ))/(P BiZ)/'
change_conclusion ZlReserved '/^(check ZlReserved$/,/^(/s/(BiLt limit twice) (BiEq size need)/(BiLt limit twice) (BiEq size twice)/'
change_conclusion ZlBounds '/^(check ZlBounds$/,/^(/s/(BiLe (BlP8 a) size)/(BiLe a size)/'
change_conclusion ZlEight '/^(check ZlEight$/,/^(/s/size (ZhRow A pick a r H)/a (ZhRow A pick a r H)/'
change_conclusion ZlRun '/^(check ZlRun$/,/^(/s/(CxPut pick H (A a) (r Rw0))/(CxPut pick H (A a) (r Rw1))/'
change_conclusion ZlPosted '/^(check ZlPosted$/,/^(/s/(BiEq (capacity U) size)/(BiEq (capacity H) size)/'
change_conclusion ZlCapacity '/^(check ZlCapacity$/,/^(/s/(BiLe (len G) (capacity G))/(BiLe (len G) (capacity F))/'
change_conclusion ZlQuietSteps '/^(check ZlQuietSteps$/,/^(/s/(BiEq (capacity U) (capacity h))/(BiEq (capacity U) limit)/'
change_conclusion ZlInduct '/^(check ZlInduct$/,/^(/s/(reach H) (P H)/(reach H) (P origin)/'
change_conclusion ZlBoot '/^(check ZlBoot$/,/^(/s/(BiEq (rows origin) Pk1)/(BiEq (rows origin) BiZ)/'
change_conclusion ZlLift '/^(check ZlLift$/,/^(/s/(capacity F) limit cutoff max F b safe/(capacity G) limit cutoff max F b safe/'
change_conclusion ZlValid '/^(check ZlValid$/,/^(/s/(BiLe (capacity H) limit)/(BiLe (capacity H) max)/'
change_conclusion ZlContracts '/^(check ZlContracts$/,/^(/s/(ZiStable safe node slot)/(ZiStable safe node L)/'
change_conclusion ZlSound '/^(check ZlSound$/,/^(/s/(mem (KDen L term env) (KDen L ty env))/(mem (KDen L ty env) (KDen L term env))/'
change_conclusion ZmExact '/^(check ZmExact$/,/^(/s/(P cap) (P n)/(P cap) (P limit)/'
change_conclusion ZmRoom '/^(check ZmRoom$/,/^(/s/(BiLe n limit)/(BiLe limit n)/'
change_conclusion ZmSlice '/^(check ZmSlice$/,/^(/s/(BiLe (BiS j) count)/(BiLe (BiS j) cap)/'
change_conclusion ZmReady '/^(check ZmReady$/,/^(/s/(BiEq (capacity origin) IaEight)/(BiEq (capacity origin) L)/'
change_conclusion ZmOrigin '/^(check ZmOrigin$/,/^(/s/(BiS (addr origin i))/(addr origin i)/'
change_conclusion ZnStream '/^(check ZnStream$/,/^(/s/(IaFill start value limit cap n/(IaFill start value limit cap cap/'
change_conclusion ZnCells '/^(check ZnCells$/,/^(/s/(BiLe (BiS j) n)/(BiLe (BiS j) cap)/'
change_conclusion ZnZeroCopy '/^(check ZnZeroCopy$/,/^(/s/(P BiZ G)/(P (BiS BiZ) G)/'
change_conclusion ZnReserve '/^(check ZnReserve$/,/^(/s/(HvPick n BiZ limit/(HvPick n n limit/'
change_conclusion ZnPair '/^(check ZnPair$/,/^(/s/(McWordEq (J slot) (word BiZ))/(McWordEq (J slot) (word L))/'
change_conclusion ZnWrites '/^(check ZnWrites$/,/^(/s/(BiLt j cap)/(BiLt j limit)/'
change_conclusion ZnOther '/^(check ZnOther$/,/^(/s/(P (G u)) (P (F u))/(P (G u)) (P (F (A u)))/'
change_conclusion ZnKeep '/^(check ZnKeep$/,/^(/s/(G (ptr j)) (H (ptr j))/(G (ptr j)) (F (ptr j))/'
change_conclusion ZnSeparated '/^(check ZnSeparated$/,/^(/s/(BiLe (BiS i) cap)/(BiLe (BiS i) L)/'
change_conclusion ZmSound '/^(check ZmSound$/,/^(/s/(I KNil term ty)/(I KNil ty term)/'
change_conclusion ZnCode '/^(check ZnCode$/,/^(/s/(word BiZ)/(word L)/'
change_conclusion ZnBounds '/^(check ZnBounds$/,/^(/s/(BiEq dn dc)/(BiEq dn bc)/'
change_conclusion ZnReady '/^(check ZnReady$/,/^(/s/(origin slot) (word BiZ)/(origin slot) (word L)/'
change_conclusion ZoInspect '/^(check ZoInspect$/,/^(/s/(P (idx (h (ptr j))))/(P (idx (h (ptr L))))/'
change_conclusion ZoExists '/^(check ZoExists$/,/^(/s/(BiEq (idx (h (ptr j))) n)/(BiEq (idx (h (ptr L))) n)/'
change_conclusion ZoUnique '/^(check ZoUnique$/,/^(/s/(P n) (P m)/(P m) (P n)/'
change_conclusion ZoScanPeak '/^(check ZoScanPeak$/,/^(/s/(BiLe (idx (h (ptr j))) (scan h L))/(BiLe (idx (h (ptr j))) (scan h j))/'
change_conclusion ZoStable '/^(check ZoStable$/,/^(/s/(BiEq (idx (G (ptr j))) n)/(BiEq (idx (h (ptr j))) n)/'
change_conclusion ZoQuiet '/^(check ZoQuiet$/,/^(/s/(P (h (ptr j)))/(P (h slot))/'
change_conclusion ZoZero '/^(check ZoZero$/,/^(/s/(BiLe (idx (h (ptr j))) BiZ)/(BiLe (idx (h (ptr j))) L)/'
change_conclusion ZoPublish '/^(check ZoPublish$/,/^(/s/(pick i (ptr q) z (h i))/(pick i q z (h i))/'
change_conclusion ZoIndex '/^(check ZoIndex$/,/^(/s/(scan (CxPut pick h i v) L)/(scan (CxPut pick h slot v) L)/'
change_conclusion ZoLength '/^(check ZoLength$/,/^(/s/(BiEq (cap G) (cap h))/(BiEq (cap G) (len h))/'
change_conclusion ZoEmpty '/^(check ZoEmpty$/,/^(/s/(ZoFlag k McZero) McEmpty/(ZoFlag k McZero) McYes/'
change_conclusion ZoMemo '/^(check ZoMemo$/,/^(/s/(BiEq (addr G j) (addr h j))/(BiEq (addr G j) (addr h i))/'
change_conclusion ZnSound '/^(check ZnSound$/,/^(/s/(mem (KDen L term env) (KDen L ty env))/(mem (KDen L ty env) (KDen L term env))/'
change_conclusion ZoObserve '/^(check ZoObserve$/,/^(/s/(capacity h) size)/(capacity h) a)/'
change_conclusion ZoPosted '/^(check ZoPosted$/,/^(/s/(len G) (BlP8 a)/(len G) a/'
change_conclusion ZoHeads '/^(check ZoHeads$/,/^(/s/(G (ptr j)) McZero/(K (ptr j)) McZero/'
change_conclusion ZoEntry '/^(check ZoEntry$/,/^(/s/(ZlSeen addr len capacity origin A dn dc)/(ZlSeen addr len capacity J A dn dc)/'
change_conclusion ZpNext '/^(check ZpNext$/,/^(/s/(at (counts a) BiZ)/(at (counts n) BiZ)/'
change_conclusion ZpBase '/^(check ZpBase$/,/^(/s/(BlP8 BiZ)/BiZ/'
change_conclusion ZpBelow '/^(check ZpBelow$/,/^(/s/(BiLe (idx (F (ptr j))) a)/(BiLe (idx (F (ptr j))) L)/'
change_conclusion ZpBuffer '/^(check ZpBuffer$/,/^(/s/(P (CxPut pick V (A i) v))/(P (CxPut pick V (D i) v))/'
change_conclusion ZpSame '/^(check ZpSame$/,/^(/s/(r Rw7)/(r Rw6)/'
change_conclusion ZpResume '/^(check ZpResume$/,/^(/s/(ok U b (word a))/(ok U b (word size))/'
change_conclusion ZpFit '/^(check ZpFit$/,/^(/s/(BiEq (idx (word a)) a)/(BiEq (idx (word a)) size)/'
change_conclusion ZpAdvance '/^(check ZpAdvance$/,/^(/s/(sizes n) limit/(sizes i) limit/'
change_conclusion ZoSound '/^(check ZoSound$/,/^(/s/(I KNil term ty)/(I KNil ty term)/'
change_conclusion ZpCommit '/^(check ZpCommit$/,/^(/s/(BiEq (scan G L) a)/(BiEq (scan F L) a)/'
change_conclusion ZpInitial '/^(check ZpInitial$/,/^(/s/(BiEq len (BlP8 a))/(BiEq len a)/'
change_conclusion ZpMiss '/^(check ZpMiss$/,/^(/s/(BiEq (len G) (BlP8 (scan G L)))/(BiEq (len G) (BlP8 (scan F L)))/'
change_conclusion ZpHit '/^(check ZpHit$/,/^(/s/k x y F fuel F b v/k y x F fuel F b v/'
change_conclusion ZpPromote '/^(check ZpPromote$/,/^(/s/(big k x y F fuel exit cost out)/(big k x y F cost exit fuel out)/'
change_conclusion ZpStores '/^(check ZpStores$/,/^(/s/(holds h) (holds G)/(holds G) (holds h)/'
change_conclusion ZpHistory '/^(check ZpHistory$/,/^(/s/(reach big H)/(reach small H)/'
change_conclusion ZpReach '/^(check ZpReach$/,/^(/s/(hi h) (Pi R/(hi origin) (Pi R/'
change_conclusion ZpInputs '/^(check ZpInputs$/,/^(/s/(safe h) (McLive (view h) t)/(safe h) (McLive (view h) McZero)/'
change_conclusion ZpSound '/^(check ZpSound$/,/^(/s/(mem (KDen L term env) (KDen L ty env))/(mem (KDen L ty env) (KDen L term env))/'
change_conclusion ZqContracts '/^(check ZqContracts$/,/^(/s/(McWordEq (F slot) (G slot))/(McWordEq (F slot) (G L))/'
change_conclusion ZqSeed '/^(check ZqSeed$/,/^(/s/(McWordEq (origin slot) McZero)/(McWordEq (origin limit) McZero)/'
change_conclusion ZqState '/^(check ZqState$/,/^(/s/(BlP8 (scan h L))/(scan h L)/'
change_conclusion ZqBound '/^(check ZqBound$/,/^(/s/^        (BiLe ceiling max)/        (BiLe max ceiling)/'
change_conclusion ZqLift '/^(check ZqLift$/,/^(/s/(sizes (scan F L))/(sizes (scan G L))/'
change_conclusion ZqSound '/^(check ZqSound$/,/^(/s/(mem (KDen L term env) (KDen L ty env))/(mem (KDen L ty env) (KDen L term env))/'
change_conclusion ZrMax '/^(check ZrMax$/,/^(/s/(read K) (K r)/(read K) (K x)/'
change_conclusion ZrGet '/^(check ZrGet$/,/^(/s/(CxGet D len j K)/(CxGet D len i K)/'
change_conclusion ZrLower '/^(check ZrLower$/,/^(/s/CxSub max (idx r) (BiS BiZ)/CxSub max (idx r) BiZ/'
change_conclusion ZrDispatch '/^(check ZrDispatch$/,/^(/s/(CxOk L H b end)/(CxOk B H b end)/'
change_conclusion ZrChain '/^(check ZrChain$/,/^(/s/use u next/use u cont/'
change_conclusion ZrPair '/^(check ZrPair$/,/^(/s/(idx x) Pk4 w/(idx y) Pk4 w/'
change_conclusion ZrMeta '/^(check ZrMeta$/,/^(/s/(K l f)/(K f l)/'
change_conclusion ZrExit '/^(check ZrExit$/,/^(/s/(P E c v)/(P E b v)/'
change_conclusion ZrPosted '/^(check ZrPosted$/,/^(/s/(ok U b (word a))/(ok H b (word a))/'
change_conclusion ZrFields '/^(check ZrFields$/,/^(/s/McZero McZero link/McZero link McZero/'
change_conclusion ZrProject '/^(check ZrProject$/,/^(/s/(sizes a) size/(sizes BiZ) size/'
change_conclusion ZrLift '/^(check ZrLift$/,/^(/s/(BiLe (len F) (capacity F))/(BiLe (len F) (capacity G))/'
change_conclusion ZrSound '/^(check ZrSound$/,/^(/s/(mem (KDen L term env) (KDen L ty env))/(mem (KDen L ty env) (KDen L term env))/'
change_conclusion ZsAt '/^(check ZsAt$/,/^(/s/j len/i len/'
change_conclusion ZsOne '/^(check ZsOne$/,/^(/s/let j (BiS i)/let j i/'
change_conclusion ZsTwo '/^(check ZsTwo$/,/^(/s/let j (BiS (BiS i))/let j (BiS i)/'
change_conclusion ZsSeven '/^(check ZsSeven$/,/^(/s/CxAdd max i Pk7/CxAdd max i Pk2/'
change_conclusion ZsHere '/^(check ZsHere$/,/^(/s/(ok F b p)/(ok F b k)/'
change_conclusion ZsStop '/^(check ZsStop$/,/^(/s/(McWordEq p McZero)/(McWordEq p k)/'
change_conclusion ZsHop '/^(check ZsHop$/,/^(/s/(F (D (BiS (FsSix i))))/(F (D (FsSix i)))/'
change_conclusion ZsReject '/^(check ZsReject$/,/^(/s/CxAdd max i Pk7/CxAdd max i Pk1/'
change_conclusion ZsStep '/^(check ZsStep$/,/^(/s/McWordEq r y/McWordEq r x/'
change_conclusion ZsLoop '/^(check ZsLoop$/,/^(/s/(ok F b v)/(ok F b p)/'
change_conclusion ZsRun '/^(check ZsRun$/,/^(/s/(CxOk miss F b ok)/(CxOk miss F BiZ ok)/'
change_conclusion ZsResult '/^(check ZsResult$/,/^(/s/(BiEq b b)/(BiEq b q)/'
change_conclusion ZsCheck '/^(check ZsCheck$/,/^(/s/(CxIf test (body K) CxTrap)/(CxIf test CxTrap (body K))/'
change_conclusion ZsBranch '/^(check ZsBranch$/,/^(/s/(yes K) (no K)/(no K) (yes K)/'
change_conclusion ZsCalc '/^(check ZsCalc$/,/^(/s/CxCalc op x y/CxCalc op y x/'
change_conclusion ZsRem '/^(check ZsRem$/,/^(/s/CxCalc ZcMod x y/CxCalc ZcMod y x/'
change_conclusion ZsFold '/^(check ZsFold$/,/^(/s/CxAdd max m r/CxAdd max r m/'
change_conclusion ZsPrefix '/^(check ZsPrefix$/,/^(/s/(BiEq b j)/(BiEq fuel j)/'
change_conclusion ZsLookup '/^(check ZsLookup$/,/^(/s/(BiLt q L)/(BiLt L q)/'
change_conclusion ZsSearch '/^(check ZsSearch$/,/^(/s/(H (ptr q))/(H (D q))/'
change_conclusion ZsProject '/^(check ZsProject$/,/^(/s/(BiLt a cutoff)/(BiLt cutoff a)/'
change_conclusion ZsExecute '/^(check ZsExecute$/,/^(/s/(CxExit exit cost out)/(CxExit exit fuel out)/'
change_conclusion ZsConvert '/^(check ZsConvert$/,/^(/s/ZpOp word idx ptr L/ZpOp word idx ptr max/'
change_conclusion ZsSound '/^(check ZsSound$/,/^(/s/(mem (KDen L term env) (KDen L ty env))/(mem (KDen L ty env) (KDen L term env))/'
change_conclusion ZtGuard '/^(check ZtGuard$/,/^(/s/(BiLe Pk8 room)/(BiLe Pk7 room)/'
change_conclusion ZtHaMul '/^(check ZtHaMul$/,/^(/s/(BiS (BiS BiZ)) p/(BiS BiZ) p/'
change_conclusion ZtHaMono '/^(check ZtHaMono$/,/^(/s/(BiLe u v)/(BiLe v u)/'
change_conclusion ZtHalf '/^(check ZtHalf$/,/^(/s/(BiLe (BiS limit) twice)/(BiLe limit twice)/'
change_conclusion ZtSelected '/^(check ZtSelected$/,/^(/s/(ZcDiv limit Pk2 half)/(ZcDiv cap Pk2 half)/'
change_conclusion ZtGrown '/^(check ZtGrown$/,/^(/s/(BiLe need size)/(BiLt need size)/'
change_conclusion ZtReuse '/^(check ZtReuse$/,/^(/s/(BiLe need cap)/(BiLe cap need)/'
change_conclusion ZtReserved '/^(check ZtReserved$/,/^(/s/(BiLe IaEight room)/(BiLe IaEight cap)/'
change_conclusion ZtInserted '/^(check ZtInserted$/,/^(/s/(BiLt i size)/(BiLt i a)/'
change_conclusion ZtLookup '/^(check ZtLookup$/,/^(/s/(BiLt a cutoff) T CxNone/(BiLt cutoff a) T CxNone/'
change_conclusion ZtProject '/^(check ZtProject$/,/^(/s/(CxExit exit cost out)/(CxExit exit fuel out)/'
change_conclusion ZtConvert '/^(check ZtConvert$/,/^(/s/ZpOp word idx ptr L/ZpOp word idx ptr max/'
change_conclusion ZtSound '/^(check ZtSound$/,/^(/s/(mem (KDen L term env) (KDen L ty env))/(mem (KDen L ty env) (KDen L term env))/'
change_conclusion ZuFrame '/^(check ZuFrame$/,/^(/s/(H q) (J q)/(H q) (G q)/'
change_conclusion ZuMove '/^(check ZuMove$/,/^(/s/(ZiCopy D A pick G a J)/(ZiCopy D A pick G a G)/'
change_conclusion ZuCells '/^(check ZuCells$/,/^(/s/(McWordEq (H (A i)) (J (A i)))/(McWordEq (H (A i)) (J (D i)))/'
change_conclusion ZuModel '/^(check ZuModel$/,/^(/s/(ZuOn live H J)/(ZuOn live G J)/'
change_conclusion ZuGrow '/^(check ZuGrow$/,/^(/s/(ZiMove D A pick G J a)/(ZiMove D A pick F J a)/'
change_conclusion ZuSelectCase '/^(check ZuSelectCase$/,/^(/s/(And B V)/(And B U)/'
change_conclusion ZuSelect '/^(check ZuSelect$/,/^(/s/(after twice)/(after need)/'
change_conclusion ZuContinue '/^(check ZuContinue$/,/^(/s/(BiLe need cap) stay/(BiLe need cap) keep/'
change_conclusion ZuReserved '/^(check ZuReserved$/,/^(/s/(ZlReserve D A pick G J a/(ZlReserve D A pick F J a/'
change_conclusion ZuPut '/^(check ZuPut$/,/^(/s/(BiLt i (BiS a))/(BiLt i a)/'
change_conclusion ZuEight '/^(check ZuEight$/,/^(/s/(BiLt i (BlP8 a))/(BiLt i a)/'
change_conclusion ZuSequence '/^(check ZuSequence$/,/^(/s/(K B n s M)/(K B n s J)/'
change_conclusion ZuAppend '/^(check ZuAppend$/,/^(/s/(K B n s M)/(K B n s U)/'
change_conclusion ZvIf '/^(check ZvIf$/,/^(/s/CxIf test B Y/CxIf test B X/'
change_conclusion ZvCheck '/^(check ZvCheck$/,/^(/s/CxCheck test T/CxCheck test S/'
change_conclusion ZvCalc '/^(check ZvCalc$/,/^(/s/CxCalc op x y T/CxCalc op y x T/'
change_conclusion ZvSub '/^(check ZvSub$/,/^(/s/CxSub max x y T/CxSub max y x T/'
change_conclusion ZvAdd '/^(check ZvAdd$/,/^(/s/CxAdd max x y T/CxAdd max x x T/'
change_conclusion ZvRead '/^(check ZvRead$/,/^(/s/CxGet D a i T/CxGet D a a T/'
change_conclusion ZvField '/^(check ZvField$/,/^(/s/ZgGet D a max i off T/ZgGet D a max off i T/'
change_conclusion ZvDispatch '/^(check ZvDispatch$/,/^(/s/ZjDispatch word k B Y/ZjDispatch word k Y B/'
change_conclusion ZvLocal '/^(check ZvLocal$/,/^(/s/ZjLocal word k x B T l/ZjLocal word k k B T l/'
change_conclusion ZvTags '/^(check ZvTags$/,/^(/s/ZjTags word idx max k x B T/ZjTags word idx max x k B T/'
change_conclusion ZvLower '/^(check ZvLower$/,/^(/s/(lower T) G b end/(lower T) F b end/'
change_conclusion ZvMax '/^(check ZvMax$/,/^(/s/(select T) G b end/(select T) G b ok/'
change_conclusion ZvPair '/^(check ZvPair$/,/^(/s/(fields T) G b end/(fields T) F b end/'
change_conclusion ZvPublish '/^(check ZvPublish$/,/^(/s/pick u q z (G u)/pick u q z (G q)/'
change_conclusion ZvSequence '/^(check ZvSequence$/,/^(/s/CxPut pick J (ptr q) z/CxPut pick G (ptr q) z/'
change_conclusion ZvMeta '/^(check ZvMeta$/,/^(/s/ZjPair D a max word idx k x y T/ZjPair D a max word idx k y x T/'
change_conclusion ZvLink '/^(check ZvLink$/,/^(/s/ZuView live A (BlP8 a) H J/ZuView live A a H J/'
change_conclusion ZvPush '/^(check ZvPush$/,/^(/s/(ok H j v)/(ok H (BiS j) v)/'
change_conclusion ZvProbe '/^(check ZvProbe$/,/^(/s/idx k x y p (ZgGoto P) T/idx k y x p (ZgGoto P) T/'
change_conclusion ZvLoop '/^(check ZvLoop$/,/^(/s/idx k x y T p/idx k x x T p/'
change_conclusion ZvRem '/^(check ZvRem$/,/^(/s/ZcMod x y K/ZcMod y x K/'
change_conclusion ZvTimes '/^(check ZvTimes$/,/^(/s/ZcDiv max y/ZcDiv max x/'
change_conclusion ZvFold '/^(check ZvFold$/,/^(/s/CxAdd max m r K/CxAdd max r m K/'
change_conclusion ZvHead '/^(check ZvHead$/,/^(/s/(head T) G fuel end/(head T) F fuel end/'
change_conclusion ZvOnce '/^(check ZvOnce$/,/^(/s/(P U b (word a))/(P J b (word a))/'
change_conclusion ZvPath '/^(check ZvPath$/,/^(/s/(ok F b v)/(ok G b v)/'
change_conclusion ZvView '/^(check ZvView$/,/^(/s/(FbAt D H) n (FbAt D G)/(FbAt D H) m (FbAt D G)/'
change_conclusion ZvLength '/^(check ZvLength$/,/^(/s/(BiLe BiZ (at (counts n) BiZ))/(BiLe limit (at (counts n) BiZ))/'
change_conclusion ZvCommit '/^(check ZvCommit$/,/^(/s/(ZuOn live H U)/(ZuOn live H G)/'
change_conclusion ZvSelected '/^(check ZvSelected$/,/^(/s/(BiLt need t) (Q t)/(BiLt need t) (Q need)/'
change_conclusion ZvReplay '/^(check ZvReplay$/,/^(/s/(Q H B n)/(Q G B n)/'
change_conclusion ZvReserve '/^(check ZvReserve$/,/^(/s/(BiLe (BlP8 a) size)/(BiLe (BlP8 a) cap)/'
change_conclusion ZvScan '/^(check ZvScan$/,/^(/s/(scan G L)/(scan G (BiS L))/'
change_conclusion ZvIdentity '/^(check ZvIdentity$/,/^(/s/(F (A i)) (F (A i))/(F (A i)) (F i)/'
change_conclusion ZvChoose '/^(check ZvChoose$/,/^(/s/(T J A size)/(T G A size)/'
change_conclusion ZvClose '/^(check ZvClose$/,/^(/s/(ZtRealloc D pick G a K)/(ZtRealloc D pick J a K)/'
change_conclusion ZvReturn '/^(check ZvReturn$/,/^(/s/(end G b v)/(end F b v)/'
change_conclusion ZvOpened '/^(check ZvOpened$/,/^(/s/(ok H b (word a))/(ok F b (word a))/'
change_conclusion ZvMiss '/^(check ZvMiss$/,/^(/s/(ok H b (word a))/(ok G b (word a))/'
change_conclusion ZvRun '/^(check ZvRun$/,/^(/s/(ok H b v)/(ok U b v)/'
change_conclusion ZvDescriptor '/^(check ZvDescriptor$/,/^(/s/(sizes (scan G L))/(sizes (scan F L))/'
change_conclusion ZvNode '/^(check ZvNode$/,/^(/s/(ZuOn live exit U)/(ZuOn live exit G)/'
change_conclusion ZvSlot '/^(check ZvSlot$/,/^(/s/(CxPut pick G i v)/(CxPut pick G a v)/'
change_conclusion ZvIncr '/^(check ZvIncr$/,/^(/s/(idx (G slot))/(idx (F slot))/'
change_conclusion ZvCarry '/^(check ZvCarry$/,/^(/s/(hi X) (state X)/(hi G) (state X)/'
change_conclusion ZvInput '/^(check ZvInput$/,/^(/s/(McWordEq x (G slot))/(McWordEq x (F slot))/'
change_conclusion ZvTick '/^(check ZvTick$/,/^(/s/(paired F) (paired H)/(paired F) (paired F)/'
change_conclusion ZvStore '/^(check ZvStore$/,/^(/s/(CxExit U cost out)/(CxExit U b out)/'
change_conclusion ZvEdit '/^(check ZvEdit$/,/^(/s/(action G U)/(action F U)/'
change_conclusion ZvChange '/^(check ZvChange$/,/^(/s/(paired F) (paired H)/(paired F) (paired F)/'
change_conclusion ZvIssue '/^(check ZvIssue$/,/^(/s/(paired F) (paired H)/(paired F) (paired F)/'
change_conclusion ZvHistory '/^(check ZvHistory$/,/^(/s/(hi G) (state G)/(hi F) (state G)/'
change_conclusion ZwRead '/^(check ZwRead$/,/^(/s/(ZgGet (addr G) (len G) max i off T)/(ZgGet (addr F) (len G) max i off T)/'
change_conclusion ZwResult '/^(check ZwResult$/,/^(/s/U c (CxExit U c z)/U c (CxExit H c z)/'
change_conclusion ZwCall '/^(check ZwCall$/,/^(/s/(ZbInputs view word slot G k x y)/(ZbInputs view word slot F k x y)/'
change_conclusion ZwFollow '/^(check ZwFollow$/,/^(/s/(addr U) (len U) max (idx w) off CxSome/(addr U) (len U) max (idx x) off CxSome/'
change_conclusion ZyExit '/^(check ZyExit$/,/^(/s/R H U/R X U/'
change_conclusion ZyMemory '/^(check ZyMemory$/,/^(/s/(BiEq (len F) (len G))/(BiEq (len F) L)/'
change_conclusion ZyGuard '/^(check ZyGuard$/,/^(/s/hi slot bare k x y/hi slot bare k y x/'
change_conclusion ZyFinish '/^(check ZyFinish$/,/^(/s/ZyJoin B k t x y u v/ZyJoin B k t x y v u/'
change_conclusion ZyWalk '/^(check ZyWalk$/,/^(/s/k x Y shallow hit T l/k x y shallow hit T l/'
change_conclusion ZyInduct '/^(check ZyInduct$/,/^(/s/KzTree logical t a i close fuel G b U c w/KzTree logical t a i close fuel F b U c w/'
change_conclusion ZyMake '/^(check ZyMake$/,/^(/s/idx B Pk2 i BiZ/idx B Pk2 BiZ i/'
change_conclusion ZyStep '/^(check ZyStep$/,/^(/s/B large t a i close fuel/B large a t i close fuel/'
change_conclusion ZyClosing '/^(check ZyClosing$/,/^(/s/B large t a i close fuel/B large t a i i fuel/'
change_conclusion ZyTree '/^(check ZyTree$/,/^(/s/t a i close fuel G b U c w/t a i close fuel G c U c w/'
change_conclusion ZyClose '/^(check ZyClose$/,/^(/s/t a i close fuel G b U c w/t a i close fuel G b H c w/'
change_conclusion ZyWrapper '/^(check ZyWrapper$/,/^(/s/(CxExit U c w)/(CxExit U b w)/'
change_conclusion ZyTail '/^(check ZyTail$/,/^(/s/(B (word Pk8) x z Y j U c w)/(B (word Pk8) x z G j U c w)/'
change_conclusion ZyStart '/^(check ZyStart$/,/^(/s/(large G b U c w)/(large F b U c w)/'
change_conclusion ZyOpen '/^(check ZyOpen$/,/^(/s/(len G) max large y x/(len G) max large x y/'
change_conclusion ZyLambda '/^(check ZyLambda$/,/^(/s/(target (word Pk8) x z Y j U c w)/(target (word Pk8) z x Y j U c w)/'
change_conclusion ZaaInputMove '/^(check ZaaInputMove$/,/^(/s/(LzCalls D (d (view G) x) under)/(LzCalls D (d (view G) a) under)/'
change_conclusion ZaaObserve '/^(check ZaaObserve$/,/^(/s/(MmReach D KNil d (view H))/(MmReach D KNil d (view F))/'
change_conclusion ZaaLoose '/^(check ZaaLoose$/,/^(/s/(G (addr G q))/(G (addr F q))/'
change_conclusion ZaaCarry '/^(check ZaaCarry$/,/^(/s/(KIn (KDen M) (KStack M) KNil term ty)/(KIn (KDen M) (KStack M) KNil ty term)/'
change_conclusion ZaaSound '/^(check ZaaSound$/,/^(/s/(let ty (d (view H) w)/(let ty (d (view F) w)/'
change_conclusion ZabNames '/^(check ZabNames$/,/^(/s/(BiS (idx a))/(BiS (BiS (idx a)))/'
change_conclusion ZabFresh '/^(check ZabFresh$/,/^(/s/(McWordEq t a)/(McWordEq t v)/'
change_conclusion ZabNext '/^(check ZabNext$/,/^(/s/(BiV (BiS counter))/(BiV counter)/'
change_conclusion ZabIssue '/^(check ZabIssue$/,/^(/s/(BiEq r (BiS counter))/(BiEq r counter)/'
change_conclusion ZabLink '/^(check ZabLink$/,/^(/s/(MmPath D KNil d S T)/(MmPath D KNil d T S)/'
change_conclusion ZabKeep '/^(check ZabKeep$/,/^(/s/KzLink D d view safe tree F H/KzLink D d view safe tree H F/'
change_conclusion ZabIndex '/^(check ZabIndex$/,/^(/s/(Not (McWordEq (word Pk3) (word Pk2)))/(Not (McWordEq (word Pk3) (word BiZ)))/'
change_conclusion ZabAlloc '/^(check ZabAlloc$/,/^(/s/(KzLeaf word (word Pk3))/(KzLeaf word (word BiZ))/'
change_conclusion ZabProduct '/^(check ZabProduct$/,/^(/s/(ZabOnly view idx addr node)/(ZabOnly view idx addr (fn k MsWord x MsWord y MsWord (node k y x)))/'
change_conclusion ZabHistory '/^(check ZabHistory$/,/^(/s/ZabBound quote S c/ZabBound quote S BiZ/'
change_conclusion ZabSound '/^(check ZabSound$/,/^(/s/(I KNil term ty)/(I KNil ty term)/'
change_conclusion ZacInit '/^(check ZacInit$/,/^(/s/(BiEq BiZ c)/(BiEq c BiZ)/'
change_conclusion ZacStay '/^(check ZacStay$/,/^(/s/(BiEq j k) (ZabTrace quote T k)/(BiEq j k) (ZabTrace quote S k)/'
change_conclusion ZacIssue '/^(check ZacIssue$/,/^(/s/(BiEq r (BiS j))/(BiEq r j)/'
change_conclusion ZacOnly '/^(check ZacOnly$/,/^(/s/(Or (KzSeen view F a) (McWordEq (XzTag idx addr H a) k)/(Or (KzSeen view F a) (McWordEq (XzTag idx addr H a) x)/'
change_conclusion ZacNew '/^(check ZacNew$/,/^(/s/(BiEq r (idx x))/(BiEq r (idx y))/'
change_conclusion ZacOld '/^(check ZacOld$/,/^(/s/(And (KzSeen view F a)/(And (KzSeen view F w)/'
change_conclusion ZacPlain '/^(check ZacPlain$/,/^(/s/(idx (H slot))/(idx (F slot))/'
change_conclusion ZacRun '/^(check ZacRun$/,/^(/s/(node k (G slot) ty G b H c w)/(node k (F slot) ty G b H c w)/'
change_conclusion ZacEditRows '/^(check ZacEditRows$/,/^(/s/(McRow T a) (McRow S a)/(McRow S a) (McRow T a)/'
change_conclusion ZacEdit '/^(check ZacEdit$/,/^(/s/(McWordEq (F slot) (G slot))/(McWordEq (G slot) (F slot))/'
change_conclusion ZacInitial '/^(check ZacInitial$/,/^(/s/(idx (origin slot))/(idx (origin L))/'
change_conclusion ZacFresh '/^(check ZacFresh$/,/^(/s/(ZabTrace quote (view H)/(ZabTrace quote (view F)/'
change_conclusion ZacMemo '/^(check ZacMemo$/,/^(/s/(idx (G slot))/(idx (h slot))/'
change_conclusion ZacDerive '/^(check ZacDerive$/,/^(/s/(known origin)/(known word)/'
change_conclusion ZacHistory '/^(check ZacHistory$/,/^(/s/(P H)/(P origin)/'
change_conclusion ZacExtend '/^(check ZacExtend$/,/^(/s/(McWordEq a t)/(McWordEq t a)/'
change_conclusion ZacColumns '/^(check ZacColumns$/,/^(/s/(McWordEq (H (addr H (BiS (idx a)))) x)/(McWordEq (H (addr H (BiS (idx a)))) y)/'
change_conclusion ZacGuard '/^(check ZacGuard$/,/^(/s/(XzFun idx addr H a) x/(XzFun idx addr H a) y/'
change_conclusion ZacLaws '/^(check ZacLaws$/,/^(/s/(McWordEq (F slot) (H slot))/(McWordEq (H slot) (F slot))/'
change_conclusion ZacLogical '/^(check ZacLogical$/,/^(/s/(known origin)/(known word)/'
change_conclusion ZacTransfer '/^(check ZacTransfer$/,/^(/s/(And (-> p q) (-> q p))/(And (-> p q) (-> p q))/'
change_conclusion ZacPhysicalNodes '/^(check ZacPhysicalNodes$/,/^(/s/(idx (H slot))/(idx (F slot))/'
change_conclusion ZacResume '/^(check ZacResume$/,/^(/s/(node k v ty U b V c w)/(node k v ty G b V c w)/'
change_conclusion ZacSim '/^(check ZacSim$/,/^(/s/target k ty) G b (CxExit V c w)/target k ty) G b (CxExit V b w)/'
change_conclusion ZacPhysicalMemo '/^(check ZacPhysicalMemo$/,/^(/s/(idx (H slot))/(idx (F slot))/'
change_conclusion ZacPhysicalCalls '/^(check ZacPhysicalCalls$/,/^(/s/(idx (H slot))/(idx (F slot))/'
change_conclusion ZacPhysical '/^(check ZacPhysical$/,/^(/s/(idx (F slot))/(idx (origin slot))/'
change_conclusion ZacReached '/^(check ZacReached$/,/^(/s/(ZiIssued key word view ZkAny slot bare P)/(ZiIssued key word view ZkAny slot target P)/'
change_conclusion ZacSound '/^(check ZacSound$/,/^(/s/(I KNil term ty)/(I KNil ty term)/'
change_conclusion ZadExit '/^(check ZadExit$/,/^(/s/(P F) (P H)/(P H) (P F)/'
change_conclusion ZadWalk '/^(check ZadWalk$/,/^(/s/(rec y a (s i) close g U r V m v)/(rec y a (s i) close g F b V m v)/'
change_conclusion ZadInduct '/^(check ZadInduct$/,/^(/s/(KzTree step t a i close fuel/(KzTree step a t i close fuel/'
change_conclusion ZadOpening '/^(check ZadOpening$/,/^(/s/(RzStep word idx addr len node)/(LxStep word idx addr len node)/'
change_conclusion ZadOpened '/^(check ZadOpened$/,/^(/s/max rec y x/max rec x y/'
change_conclusion ZadTail '/^(check ZadTail$/,/^(/s/(node (word Pk8) x z/(node (word Pk9) x z/'
change_conclusion ZadStart '/^(check ZadStart$/,/^(/s/            (P origin)/            (P (CxPut pick origin slot McZero))/'
change_conclusion ZadPlain '/^(check ZadPlain$/,/^(/s/(hist F) (hist H)/(hist H) (hist F)/'
change_conclusion ZadFresh '/^(check ZadFresh$/,/^(/s/(hist F) (hist H)/(hist H) (hist F)/'
change_conclusion ZadWrite '/^(check ZadWrite$/,/^(/s/(hist F) (hist H)/(hist H) (hist F)/'
change_conclusion ZadClosing '/^(check ZadClosing$/,/^(/s/(LxStep word idx addr len node)/(RzStep word idx addr len node)/'
change_conclusion ZadSortRead '/^(check ZadSortRead$/,/^(/s/(H (addr H (BiS (idx u))))/(F (addr F (BiS (idx u))))/'
change_conclusion ZadSorted '/^(check ZadSorted$/,/^(/s/(P F) (P H)/(P H) (P F)/'
change_conclusion ZadSaved '/^(check ZadSaved$/,/^(/s/(P F) (P H)/(P H) (P F)/'
change_conclusion ZadValue '/^(check ZadValue$/,/^(/s/(Q v) (Q w)/(Q w) (Q v)/'
change_conclusion ZadCall '/^(check ZadCall$/,/^(/s/(infer t (BiS depth)/(infer t depth/'
change_conclusion ZadGateOk '/^(check ZadGateOk$/,/^(/s/(And (McWordEq k (word Pk9))/(And (McWordEq k (word Pk8))/'
change_conclusion ZadSequence '/^(check ZadSequence$/,/^(/s/(infer z (BiS depth) N n F b t)/(infer y (BiS depth) N n F b t)/'
change_conclusion ZadPhysical '/^(check ZadPhysical$/,/^(/s/(McOne McI t v)/(McOne McW t v)/'
change_conclusion ZadWrites '/^(check ZadWrites$/,/^(/s/(McOne McI t v)/(McOne McI v t)/'
change_conclusion ZadResult '/^(check ZadResult$/,/^(/s/(let inferred (d (view G) w)/(let inferred (d (view H) w)/'
change_conclusion ZadStored '/^(check ZadStored$/,/^(/s/(KsMember M term inferred)/(KsMember M inferred term)/'
change_conclusion ZadReturned '/^(check ZadReturned$/,/^(/s/CxExit G c w/CxExit H c w/'
change_conclusion ZadTrace '/^(check ZadTrace$/,/^(/s/(hist F) (hist H) (lo H)/(hist F) (hist H) (lo E)/'
change_conclusion ZadLink '/^(check ZadLink$/,/^(/s/(MmPath D KNil d (view h) (view G))/(MmPath D KNil d (view G) (view h))/'
change_conclusion ZadRow '/^(check ZadRow$/,/^(/s/(Q (d H root))/(Q (d F root))/'
change_conclusion ZadCarry '/^(check ZadCarry$/,/^(/s/(McLive (view H) w)/(McLive (view F) w)/'
change_conclusion ZadEnd '/^(check ZadEnd$/,/^(/s/(MmPath D KNil d (view F) (view H))/(MmPath D KNil d (view H) (view F))/'
change_conclusion ZadFinish '/^(check ZadFinish$/,/^(/s/(d (view E) w)/(d (view S) w)/'
change_conclusion ZadSecond '/^(check ZadSecond$/,/^(/s/(BiS (BiS (BiS (idx root))))/(BiS (BiS (idx root)))/'
change_conclusion ZadFields '/^(check ZadFields$/,/^(/s/(key (word Pk9) x y McZero)/(key (word Pk9) y x McZero)/'
change_conclusion ZadSound '/^(check ZadSound$/,/^(/s/(I KNil term ty)/(I KNil ty term)/'
change_conclusion ZaeAcross '/^(check ZaeAcross$/,/^(/s/LzQuote e view safe tree/LzQuote e view hi tree/'
change_conclusion ZaeOpen '/^(check ZaeOpen$/,/^(/s/(tree W a) BiZ (tree W y)/(tree W y) BiZ (tree W a)/'
change_conclusion ZaeClose '/^(check ZaeClose$/,/^(/s/(tree G t) (tree Y z)/(tree G a) (tree Y z)/'
change_conclusion ZaeBefore '/^(check ZaeBefore$/,/^(/s/(hist B) (hist F) (lo B)/(hist F) (hist B) (lo B)/'
change_conclusion ZaeStable '/^(check ZaeStable$/,/^(/s/(quote (view H) t)/(quote (view F) t)/'
change_conclusion ZaeFamily '/^(check ZaeFamily$/,/^(/s/(e (view J) z)/(e (view N) z)/'
change_conclusion ZaePath '/^(check ZaePath$/,/^(/s/(MxInductive (MmBasis D) KNil d P) (P (view N))/(MxInductive (MmBasis D) KNil d P) (P (view J))/'
change_conclusion ZaeFresh '/^(check ZaeFresh$/,/^(/s/(idx (B slot))/(idx (C slot))/'
change_conclusion ZaeCase '/^(check ZaeCase$/,/^(/s/(And (P a) (P b))/(And (P a) (P a))/'
change_conclusion ZaeFork '/^(check ZaeFork$/,/^(/s/(ZzLocals (BiFork k s x y) n)/(ZzLocals (BiFork k s y x) n)/'
change_conclusion ZaeBound '/^(check ZaeBound$/,/^(/s/(ZzOccurs i (quote (view G) t)) (BiLe i n)/(ZzOccurs i (quote (view G) t)) (BiLt i n)/'
change_conclusion ZaeSort '/^(check ZaeSort$/,/^(/s/(KSort (levels level))/(KSort (levels ty))/'
change_conclusion ZaeInput '/^(check ZaeInput$/,/^(/s/(LzCalls D B (MzUnder D A))/(LzCalls D B (MzUnder D B))/'
change_conclusion ZaeOlder '/^(check ZaeOlder$/,/^(/s/(BiLe i old)/(BiLt i old)/'
change_conclusion ZaeIssue '/^(check ZaeIssue$/,/^(/s/(word serial) ty H b G n a/(word serial) ty h b G n a/'
change_conclusion ZaeLink '/^(check ZaeLink$/,/^(/s/(MxInductive (MmBasis D) KNil d P) (P (view N))/(MxInductive (MmBasis D) KNil d P) (P (view J))/'
change_conclusion ZaeKids '/^(check ZaeKids$/,/^(/s/McSyntax (McRow (view S) y)/McSyntax (McRow (view S) x)/'
change_conclusion ZaeSound '/^(check ZaeSound$/,/^(/s/(KIn (KDen M) (KStack M) KNil term ty)/(KIn (KDen M) (KStack M) KNil ty term)/'
change_conclusion ZafHere '/^(check ZafHere$/,/^(/s/(VTwo v (g serial))/(VTwo (g serial) (g serial))/'
change_conclusion ZafApart '/^(check ZafApart$/,/^(/s/(VTwo v (g i))/(VTwo v v)/'
change_conclusion ZafRequote '/^(check ZafRequote$/,/^(/s/BqQuote p atoms j t z/BqQuote p atoms g t z/'
change_conclusion ZafUnique '/^(check ZafUnique$/,/^(/s/(P x) (P y)/(P x) (P x)/'
change_conclusion ZafCarry '/^(check ZafCarry$/,/^(/s/(MlGraphClose v ty (d (view Y) z))/(MlGraphClose v ty (d (view G) z))/'
change_conclusion ZafDomain '/^(check ZafDomain$/,/^(/s/(BqQuote q a env t (d (view S) x))/(BqQuote q a env t (d (view A) x))/'
change_conclusion ZafLocal '/^(check ZafLocal$/,/^(/s/(MzUnder D A v u z)/(MzUnder D A v z u)/'
change_conclusion ZafOld '/^(check ZafOld$/,/^(/s/(MzUnder D A v u z)/(MzUnder D A v u ty)/'
change_conclusion ZafExit '/^(check ZafExit$/,/^(/s/(BiRow (quote (view F) w) BiZ r)/(BiRow (quote (view H) w) BiZ r)/'
change_conclusion ZafEnd '/^(check ZafEnd$/,/^(/s/(MlGraphClose v ty (d (view Y) z))/(MlGraphClose v ty (d (view U) z))/'
change_conclusion ZafLet '/^(check ZafLet$/,/^(/s/BiFork k BiS X Y/BiFork k BiStay X Y/'
change_conclusion ZafApp '/^(check ZafApp$/,/^(/s/(BiFork k BiStay X Y)/(BiFork k BiS X Y)/'
change_conclusion ZafCommit '/^(check ZafCommit$/,/^(/s/(MxOpen (MmBasis D) KNil d E McI root v)/(MxOpen (MmBasis D) KNil d H McI root v)/'
change_conclusion ZafFinish '/^(check ZafFinish$/,/^(/s/(McSyntax (McRow (view E) w))/(McSyntax (McRow (view H) w))/'
change_conclusion ZafEdit '/^(check ZafEdit$/,/^(/s/(ZafClosed (tree E v))/(ZafClosed (tree H v))/'
change_conclusion ZafStore '/^(check ZafStore$/,/^(/s/(test (tree E u) (tree E v))/(test (tree E v) (tree E u))/'
change_conclusion ZafRead '/^(check ZafRead$/,/^(/s/(McTypeAt S root)/(McHeadAt S root)/'
change_conclusion ZafScope '/^(check ZafScope$/,/^(/s/(quote (view H) t)/(quote (view F) w)/'
change_conclusion ZafLift '/^(check ZafLift$/,/^(/s/(MzUnder D A v u z)/(MzUnder D A v z u)/'
change_conclusion ZafBefore '/^(check ZafBefore$/,/^(/s/(BiLe (BiS b) serial)/(BiLe b serial)/'
change_conclusion ZafCold '/^(check ZafCold$/,/^(/s/(BiV serial) (tree H x)/(BiV serial) (tree H t)/'
change_conclusion ZafExpose '/^(check ZafExpose$/,/^(/s/(test (tree H root) (tree H w))/(test (tree H w) (tree H root))/'
change_conclusion ZafWrite '/^(check ZafWrite$/,/^(/s/(test (tree H root) (tree H w))/(test (tree H w) (tree H root))/'
change_conclusion ZafLeafRun '/^(check ZafLeafRun$/,/^(/s/(MzUnder D A v u z)/(MzUnder D A v z u)/'
change_conclusion ZafLookup '/^(check ZafLookup$/,/^(/s/(test (tree H root) (tree H v))/(test (tree H v) (tree H root))/'
change_conclusion ZafSound '/^(check ZafSound$/,/^(/s/(I KNil term ty)/(I KNil ty term)/'
change_conclusion ZagEmpty '/^(check ZagEmpty$/,/^(/s/(ZafMemo idx addr H root) McZero/(XzArg idx addr H root) McZero/'
change_conclusion ZagKeep '/^(check ZagKeep$/,/^(/s/(test (tree E u) (tree E v))/(test (tree E v) (tree E u))/'
change_conclusion ZagRepeat '/^(check ZagRepeat$/,/^(/s/(McWordEq w v)/(McWordEq root v)/'
change_conclusion ZagSound '/^(check ZagSound$/,/^(/s/(MzUnder D A u x z)/(MzUnder D A u z x)/'
change_conclusion ZahHit '/^(check ZahHit$/,/^(/s/(I KNil (d S x) (d S y))/(I KNil (d S y) (d S x))/'
change_conclusion ZahStore '/^(check ZahStore$/,/^(/s/(MxStep (ZahBasis D A v) KNil d S T)/(MxStep (MmBasis D) KNil d S T)/'
change_conclusion ZahPoint '/^(check ZahPoint$/,/^(/s/(McPointer McTypeAt (view H) root/(McPointer McHeadAt (view H) root/'
change_conclusion ZahWeaken '/^(check ZahWeaken$/,/^(/s/(Q McC x y)/(Q McC y x)/'
change_conclusion ZahStep '/^(check ZahStep$/,/^(/s/(MxComplete B KNil d S)/(MxComplete B KNil d T)/'
change_conclusion ZahEnter '/^(check ZahEnter$/,/^(/s/(MxStep B KNil d X Y)/(MxStep B KNil d Y X)/'
change_conclusion ZahEdit '/^(check ZahEdit$/,/^(/s/(BiS (BiS (idx root)))/(BiS (idx root))/'
change_conclusion ZahTrack '/^(check ZahTrack$/,/^(/s/(MxReach B KNil d T)/(MxReach (MmBasis D) KNil d T)/'
change_conclusion ZahSound '/^(check ZahSound$/,/^(/s/ (I KNil (BqConst u) A)//'
change_conclusion ZaiBase '/^(check ZaiBase$/,/^(/s/(I KNil x y)/(I KNil y x)/'
change_conclusion ZaiStep '/^(check ZaiStep$/,/^(/s/(MxComplete C KNil d S)/(MxComplete C KNil d T)/'
change_conclusion ZaiEnter '/^(check ZaiEnter$/,/^(/s/(MxStep C KNil d X Y)/(MxStep B KNil d X Y)/'
change_conclusion ZaiHit '/^(check ZaiHit$/,/^(/s/(I KNil (d S x) (d S y))/(I KNil (d S y) (d S x))/'
change_conclusion ZaiStore '/^(check ZaiStore$/,/^(/s/(MxStep (ZaiBasis D G) KNil d S T)/(MxStep (ZaiBasis D G) KNil d T S)/'
change_conclusion ZaiLam '/^(check ZaiLam$/,/^(/s/(KPi A codomain)/(KPi A body)/'
change_conclusion ZaiLimit '/^(check ZaiLimit$/,/^(/s/(BiLt i s)/(BiLt s i)/'
change_conclusion ZaiBind '/^(check ZaiBind$/,/^(/s/(Q (p k a b))/(Q (p k b a))/'
change_conclusion ZaiOpen '/^(check ZaiOpen$/,/^(/s/(ZzOccurs i L)/(ZzOccurs i Y)/'
change_conclusion ZaiClose '/^(check ZaiClose$/,/^(/s/ZzOccurs i Z/ZzOccurs i T/'
change_conclusion ZaiSame '/^(check ZaiSame$/,/^(/s/(ZafEnv g s v) T A/(ZafEnv g b v) T A/'
change_conclusion ZaiExtend '/^(check ZaiExtend$/,/^(/s/ZaiDecl D J p atoms j table S i/ZaiDecl D G p atoms j table S i/'
change_conclusion ZaiLocal '/^(check ZaiLocal$/,/^(/s/(I KNil x t)/(I KNil t x)/'
change_conclusion ZaiFork '/^(check ZaiFork$/,/^(/s/(ZzOccurs i Y)/(ZzOccurs i X)/'
change_conclusion ZaiName '/^(check ZaiName$/,/^(/s/(BiEq i s)/(BiLt i s)/'
change_conclusion ZaiRoot '/^(check ZaiRoot$/,/^(/s/mem (KDen M x env) (KDen M t env)/mem (KDen M t env) (KDen M x env)/'
change_conclusion ZaiReturn '/^(check ZaiReturn$/,/^(/s/ZaiUnder D (ZaiPush G A v) x t/ZaiUnder D G x t/'
change_conclusion ZaiAcross '/^(check ZaiAcross$/,/^(/s/MlGraphClose v ty b/MlGraphClose v ty u/'
change_conclusion ZaiDomain '/^(check ZaiDomain$/,/^(/s/ZaiUnder D G A u/ZaiUnder D G u A/'
change_conclusion ZaiPair '/^(check ZaiPair$/,/^(/s/ZaiUnder D G x t/ZaiUnder D G t x/'
change_conclusion ZaiLambda '/^(check ZaiLambda$/,/^(/s/ZaiUnder D G x t/ZaiUnder D G t x/'
change_conclusion ZaiFieldsRule '/^(check ZaiFieldsRule$/,/^(/s/ZaiUnder D G x t/ZaiUnder D G t x/'
change_conclusion ZaiProbe '/^(check ZaiProbe$/,/^(/s/(ZafHit view tree test E root w)/(ZafHit view tree test H root w)/'
change_conclusion ZaiSaved '/^(check ZaiSaved$/,/^(/s/test (tree E root) (tree E w)/test (tree H root) (tree E w)/'
change_conclusion ZaiIdentity '/^(check ZaiIdentity$/,/^(/s/(BiFork h BiS B B)/(BiFork h BiS B (BiB BiZ))/'
change_conclusion ZaiPushReach '/^(check ZaiPushReach$/,/^(/s/MxInductive (ZaiBasis D J)/MxInductive (ZaiBasis D G)/'
change_conclusion ZaiStack '/^(check ZaiStack$/,/^(/s/(I KNil (d H u) (d H w))/(I KNil (d H w) (d H u))/'
change_conclusion ZaiPull '/^(check ZaiPull$/,/^(/s/test (tree S root) (tree E w)/test (tree E root) (tree E w)/'
change_conclusion ZaiLocalRun '/^(check ZaiLocalRun$/,/^(/s/test (tree E root) (tree E w)/test (tree E w) (tree E root)/'
change_conclusion ZaiBinder '/^(check ZaiBinder$/,/^(/s/ZafHit view tree test E root w/ZafHit view tree test E w root/'
change_conclusion ZaiSound '/^(check ZaiSound$/,/^(/s/mem (KDen M x0 env) (KDen M t0 env)/mem (KDen M t0 env) (KDen M x0 env)/'
change_conclusion ZajKeep '/^(check ZajKeep$/,/^(/s/(ZajIndex quote Y h)/(ZajIndex quote X h)/'
change_conclusion ZajIssue '/^(check ZajIssue$/,/^(/s/McWordEq (h r) t/McWordEq (h j) t/'
change_conclusion ZajTrace '/^(check ZajTrace$/,/^(/s/McWordEq (h r) t/McWordEq (h j) t/'
change_conclusion ZajEmpty '/^(check ZajEmpty$/,/^(/s/(BiRow X l BiZ)/(BiRow X BiZ l)/'
change_conclusion ZajNoLocal '/^(check ZajNoLocal$/,/^(/s/(BiLt BiZ i)/(BiLt i BiZ)/'
change_conclusion ZajClosed '/^(check ZajClosed$/,/^(/s/(BiS (BiS (BiS (BiS (idx t)))))/(BiS (BiS (BiS (idx t))))/'
change_conclusion ZajRight '/^(check ZajRight$/,/^(/s/(BiS (BiS (idx t)))/(BiS (idx t))/'
change_conclusion ZajSort '/^(check ZajSort$/,/^(/s/(W KNil u (KSort i))/(W KNil (KSort i) u)/'
change_conclusion ZajTable '/^(check ZajTable$/,/^(/s/(McR (McRow S t))/(McL (McRow S t))/'
change_conclusion ZajBefore '/^(check ZajBefore$/,/^(/s/(P (tree E y))/(P (tree H y))/'
change_conclusion ZajAt '/^(check ZajAt$/,/^(/s/(P (tree A y))/(P (tree A t))/'
change_conclusion ZajRow '/^(check ZajRow$/,/^(/s/(key (word i) x y McZero)/(key (word i) y x McZero)/'
change_conclusion ZajGuard '/^(check ZajGuard$/,/^(/s/(KzSeen view G v)/(KzSeen view F v)/'
change_conclusion ZajFresh '/^(check ZajFresh$/,/^(/s/(P (BiV (BiS (idx (B slot)))))/(P (BiV (idx (B slot))))/'
change_conclusion ZajDomain '/^(check ZajDomain$/,/^(/s/(P (tree S x))/(P (tree S a))/'
change_conclusion ZajFields '/^(check ZajFields$/,/^(/s/(BiRunOpen L BiZ Y X)/(BiRunOpen L BiZ X Y)/'
change_conclusion ZajLift '/^(check ZajLift$/,/^(/s/(McRow (view H) v)/(McRow (view F) v)/'
change_conclusion ZajLeaf '/^(check ZajLeaf$/,/^(/s/(BiV (idx f))/(BiV (idx y))/'
change_conclusion ZajReach '/^(check ZajReach$/,/^(/s/ZabTrace quote (view F) (idx (F slot))/ZabTrace quote (view F) (idx (origin slot))/'
change_conclusion ZajGate '/^(check ZajGate$/,/^(/s/(BiS (BiS (BiS (BiS (idx root)))))/(BiS (BiS (BiS (idx root))))/'
change_conclusion ZajEnd '/^(check ZajEnd$/,/^(/s/(McLive (view E) t)/(McLive (view S) t)/'
change_conclusion ZajColumns '/^(check ZajColumns$/,/^(/s/(P (view S) (S (addr S (idx root)))/(P (view S) (S (addr S (BiS (idx root))))/'
change_conclusion ZajPhysical '/^(check ZajPhysical$/,/^(/s/(BiS (BiS (idx root)))/(BiS (idx root))/'
change_conclusion ZajTagged '/^(check ZajTagged$/,/^(/s/(BiV (idx (S (addr S (BiS (idx root))))))/(BiV (idx (S (addr S (idx root)))))/'
change_conclusion ZajBinder '/^(check ZajBinder$/,/^(/s/ZafHit view tree test E root w/ZafHit view tree test E w root/'
change_conclusion ZajLocal '/^(check ZajLocal$/,/^(/s/table) E root w/table) E w root/'
change_conclusion ZajStable '/^(check ZajStable$/,/^(/s/McPrefix (view h) (view H)/McPrefix (view H) (view h)/'
change_conclusion ZajRun '/^(check ZajRun$/,/^(/s/(I KNil x0 t0)/(I KNil t0 x0)/'
change_conclusion ZajBuckets '/^(check ZajBuckets$/,/^(/s/(McLive (view F) (F (ptr j)))/(McLive (view F) (F slot))/'
change_conclusion ZajPermit '/^(check ZajPermit$/,/^(/s/(key (word Pk3) f y McZero)/(key (word Pk3) y f McZero)/'
change_conclusion ZajStore '/^(check ZajStore$/,/^(/s/(McOne McI t v)/(McOne McW t v)/'
change_conclusion ZajEdit '/^(check ZajEdit$/,/^(/s/(edits hi) (edits lo)/(edits lo) (edits hi)/'
change_conclusion ZajWrites '/^(check ZajWrites$/,/^(/s/(lo h) (KzSeen view h t)/(lo h) (KzSeen view h v)/'
change_conclusion ZajSound '/^(check ZajSound$/,/^(/s/mem (KDen M x0 env) (KDen M t0 env)/mem (KDen M t0 env) (KDen M x0 env)/'
change_conclusion ZakCarry '/^(check ZakCarry$/,/^(/s/(test (tree N x) (tree N y))/(test (tree N y) (tree N x))/'
change_conclusion ZakEmpty '/^(check ZakEmpty$/,/^(/s/(test (tree S x) (tree S t))/(test (tree S t) (tree S x))/'
change_conclusion ZakMemo '/^(check ZakMemo$/,/^(/s/(ZafHit view tree test E root w)/(ZafHit view tree test S root w)/'
change_conclusion ZakDepth '/^(check ZakDepth$/,/^(/s/(BiLe depth FgLimit)/(BiLt depth FgLimit)/'
change_conclusion ZakInduct '/^(check ZakInduct$/,/^(/s/(BiLe d FgLimit)/(BiLt d FgLimit)/'
change_conclusion ZakSort '/^(check ZakSort$/,/^(/s/(I KNil x y)/(I KNil y x)/'
change_conclusion ZakIdentity '/^(check ZakIdentity$/,/^(/s/(McPrefix (view S) (view E))/(McPrefix (view E) (view S))/'
change_conclusion ZakLocal '/^(check ZakLocal$/,/^(/s/ZaiOut view tree test root S E w/ZaiOut view tree test w S E root/'
change_conclusion ZakRaised '/^(check ZakRaised$/,/^(/s/(BlP64 (BlP64 BiZ))/(BlP64 BiZ)/'
change_conclusion ZakFinite '/^(check ZakFinite$/,/^(/s/(UvFinite i)/(UvFinite UvZero)/'
change_conclusion ZakPrior '/^(check ZakPrior$/,/^(/s/(McPointer McTypeAt A x y)/(McPointer McHeadAt A x y)/'
change_conclusion ZakStart '/^(check ZakStart$/,/^(/s/(test (tree S x) (tree S t))/(test (tree S t) (tree S x))/'
change_conclusion ZakParse '/^(check ZakParse$/,/^(/s/(P (view S))/(P (view origin))/'
change_conclusion ZakMove '/^(check ZakMove$/,/^(/s/ZafCache view tree test N/ZafCache view tree test A/'
change_conclusion ZakUniverse '/^(check ZakUniverse$/,/^(/s/ZaiOut view tree test root S E w/ZaiOut view tree test root E S w/'
change_conclusion ZakJoin '/^(check ZakJoin$/,/^(/s/(P N)/(P A)/'
change_conclusion ZakFork '/^(check ZakFork$/,/^(/s/(ZaiOut view tree test root S E w)))/(ZaiOut view tree test root E S w)))/'
change_conclusion ZakBinder '/^(check ZakBinder$/,/^(/s/ZaiOut view tree test root S E w/ZaiOut view tree test root S E root/'
change_conclusion ZakStep '/^(check ZakStep$/,/^(/s/ZaiOut view tree test root S E w/ZaiOut view tree test w S E root/'
change_conclusion ZakRun '/^(check ZakRun$/,/^(/s/(I KNil x0 t0)/(I KNil t0 x0)/'
change_conclusion ZakSound '/^(check ZakSound$/,/^(/s/(MrInf D KNil x0 t0)/(MrInf D KNil t0 x0)/'
change_conclusion ZakRef '/^(check ZakRef$/,/^(/s/(A h b ok no trap) (A h b ok no trap)/(A h b ok no trap) (A h b ok no False)/'
change_conclusion ZakIf '/^(check ZakIf$/,/^(/s/CxIf t B D h/CxIf t D B h/'
change_conclusion ZakCalc '/^(check ZakCalc$/,/^(/s/CxCalc op x y g h/CxCalc op y x g h/'
change_conclusion ZakAdd '/^(check ZakAdd$/,/^(/s/CxAdd max x y g h/CxAdd max y x g h/'
change_conclusion ZakMinus '/^(check ZakMinus$/,/^(/s/CxSub max x y g h/CxSub max y x g h/'
change_conclusion ZakGet '/^(check ZakGet$/,/^(/s/CxGet ptr len i g h/CxGet ptr i len g h/'
change_conclusion ZakSend '/^(check ZakSend$/,/^(/s/JzSend B h b/JzSend A h b/'
change_conclusion ZakEntry '/^(check ZakEntry$/,/^(/s/CpMemo ptr len max a B/CpMemo ptr len max a A/'
change_conclusion ZakGuard '/^(check ZakGuard$/,/^(/s/B t d S)) S b (CxExit E r w)/B t d S)) S b (CxExit S r w)/'
change_conclusion ZakLamThen '/^(check ZakLamThen$/,/^(/s/(G v H c E r w)/(G w H c E r w)/'
change_conclusion ZakLam '/^(check ZakLam$/,/^(/s/node B head root depth x y k/node B head root depth y x k/'
change_conclusion ZakFold '/^(check ZakFold$/,/^(/s/(ZakFixed op t d k x y S b E r w)/(ZakFixed op t d k y x S b E r w)/'
change_conclusion ZakUnfold '/^(check ZakUnfold$/,/^(/s/(op (ZakFixed op) t d k x y S b E r w)/(op (ZakFixed op) t d k x y E b S r w)/'
change_conclusion ZakSplit '/^(check ZakSplit$/,/^(/s/(C S b E r w)/(B S b E r w)/'
change_conclusion ZakMonotone '/^(check ZakMonotone$/,/^(/s/op B root depth k x y S b E r w/op B root depth k y x S b E r w/'
change_conclusion ZakProject '/^(check ZakProject$/,/^(/s/(KzSeen view S y)/(KzSeen view S x)/'
change_conclusion ZakRecursive '/^(check ZakRecursive$/,/^(/s/(mem (KDen M x0 env) (KDen M t0 env))/(mem (KDen M t0 env) (KDen M x0 env))/'
change_conclusion ZalFamily '/^(check ZalFamily$/,/^(/s/(ZaiHead D J ty (KSort j))/(ZaiHead D G ty (KSort j))/'
change_conclusion ZalSequence '/^(check ZalSequence$/,/^(/s/tail level level2 G q/tail level2 level G q/'
change_conclusion ZalLam '/^(check ZalLam$/,/^(/s/node B head tail root depth x y k/node B head tail root depth y x k/'
change_conclusion ZalQuote '/^(check ZalQuote$/,/^(/s/(ZaiUnder D G x t)/(ZaiUnder D G t x)/'
change_conclusion ZalCodeSucc '/^(check ZalCodeSucc$/,/^(/s/(R (BiS u) (UvSucc i))/(R u (UvSucc i))/'
change_conclusion ZalPositive '/^(check ZalPositive$/,/^(/s/(-> (BiNe v BiZ) (j UvZ))/(-> (BiNe v BiZ) (Not (j UvZ)))/'
change_conclusion ZalOrder '/^(check ZalOrder$/,/^(/s/(-> (i r) (j r))/(-> (j r) (i r))/'
change_conclusion ZalStrict '/^(check ZalStrict$/,/^(/s/(-> (UvSucc j r) (j r))/(-> (j r) (UvSucc j r))/'
change_conclusion ZalHigh '/^(check ZalHigh$/,/^(/s/(UvSame i i)/(UvSame i j)/'
change_conclusion ZalLow '/^(check ZalLow$/,/^(/s/(UvSame j j)/(UvSame i j)/'
change_conclusion ZalForm '/^(check ZalForm$/,/^(/s/(I KNil (KPi A body) (KSort k))/(I KNil (KPi A body) (KSort j))/'
change_conclusion ZalProduct '/^(check ZalProduct$/,/^(/s/(ZaiUnder D G x t)/(ZaiUnder D G t x)/'
change_conclusion ZalStep '/^(check ZalStep$/,/^(/s/(ZaiOut view tree test root S E w)/(ZaiOut view tree test root E S w)/'
change_conclusion ZalRun '/^(check ZalRun$/,/^(/s/(MrInf D KNil x0 t0)/(MrInf D KNil t0 x0)/'
change_conclusion ZalSound '/^(check ZalSound$/,/^(/s/(I KNil x0 t0)/(I KNil t0 x0)/'
change_conclusion ZalFields '/^(check ZalFields$/,/^(/s/(KSort h)/(KSort j)/'
change_conclusion ZalChoice '/^(check ZalChoice$/,/^(/s/(node (word HxSort) m (word BiZ) G q H c w)/(node (word HxSort) v (word BiZ) G q H c w)/'
change_conclusion ZalMonotone '/^(check ZalMonotone$/,/^(/s/op B root depth k x y S mid/op B root depth k x y E mid/'
change_conclusion ZalCases '/^(check ZalCases$/,/^(/s/(Not (McWordEq k (word Pk8)))/(McWordEq k (word Pk8))/'
change_conclusion ZalBinder '/^(check ZalBinder$/,/^(/s/(McPrefix (view S) (view E))/(McPrefix (view E) (view S))/'
change_conclusion ZalDispatch '/^(check ZalDispatch$/,/^(/s/(ZajDomains quote (view T) table)/(ZajDomains quote (view T) (fn i BiI (table (BiS i))))/'
change_conclusion ZalRecursive '/^(check ZalRecursive$/,/^(/s/(mem (KDen M x0 env) (KDen M t0 env))/(mem (KDen M t0 env) (KDen M x0 env))/'
change_conclusion ZamBeta '/^(check ZamBeta$/,/^(/s/(W KNil (KApp f x) v)/(W KNil (KApp f z) v)/'
change_conclusion ZamLet '/^(check ZamLet$/,/^(/s/(W KNil (KLet x u) v)/(W KNil (KLet u x) v)/'
change_conclusion ZamRefl '/^(check ZamRefl$/,/^(/s/(W KNil x x)/(W KNil x KTop)/'
change_conclusion ZamNeutral '/^(check ZamNeutral$/,/^(/s/(W KNil (KApp f x) (KApp h x))/(W KNil (KApp f x) (KApp h h))/'
change_conclusion ZamSortRead '/^(check ZamSortRead$/,/^(/s/(H (addr H (BiS (idx u))))/(F (addr F (BiS (idx u))))/'
change_conclusion ZamReadAtom '/^(check ZamReadAtom$/,/^(/s/(W KNil x (KSort i))/(W KNil (KSort i) x)/'
change_conclusion ZamFields '/^(check ZamFields$/,/^(/s/(ZaiSort D p atoms table T j)/(ZaiSort D p atoms table T i)/'
change_conclusion ZamOpen '/^(check ZamOpen$/,/^(/s/(MfGraphOpen u x z)/(MfGraphOpen x u z)/'
change_conclusion ZamLetTree '/^(check ZamLetTree$/,/^(/s/(W KNil t v)/(W KNil v t)/'
change_conclusion ZamArgSort '/^(check ZamArgSort$/,/^(/s/(UvSucc i)/i/'
change_conclusion ZamArgLocal '/^(check ZamArgLocal$/,/^(/s/(BiSame (table i) A)/(BiSame (table i) X)/'
change_conclusion ZamArgument '/^(check ZamArgument$/,/^(/s/(ZaiCover R A)/(ZaiCover R X)/'
change_conclusion ZamFlat '/^(check ZamFlat$/,/^(/s/(Q (KApp a b))/(Q (KApp b a))/'
change_conclusion ZamStay '/^(check ZamStay$/,/^(/s/(ZaiHead D G x y)/(ZaiHead D G x KTop)/'
change_conclusion ZamApp '/^(check ZamApp$/,/^(/s/(BqQuote p atoms g (BiFork h BiStay H X) y)/(BqQuote p atoms g (BiFork h BiStay X H) y)/'
change_conclusion ZamBetaTree '/^(check ZamBetaTree$/,/^(/s/(W KNil t v)/(W KNil v t)/'
change_conclusion ZamCollect '/^(check ZamCollect$/,/^(/s/(rec z (BiS depth) H j L m w)/(rec z (BiS depth) F j L m w)/'
change_conclusion ZamResume '/^(check ZamResume$/,/^(/s/(addr L /(addr H /'
change_conclusion ZamCold '/^(check ZamCold$/,/^(/s/(ZaiHead D J u y)/(ZaiHead D J y u)/'
change_conclusion ZamZeta '/^(check ZamZeta$/,/^(/s/(BqQuote p atoms g (tree G v) y)/(BqQuote p atoms g (tree h v) y)/'
change_conclusion ZamAdvance '/^(check ZamAdvance$/,/^(/s/(ZaiHead D J u y)/(ZaiHead D J u u)/'
change_conclusion ZamReduce '/^(check ZamReduce$/,/^(/s/(W KNil x y)/(W KNil y x)/'
change_conclusion ZamSort '/^(check ZamSort$/,/^(/s/(W KNil x (KSort (levels w)))/(W KNil x (KSort UvZero))/'
change_conclusion ZamBinder '/^(check ZamBinder$/,/^(/s/(ZaiOut view tree test root S E w)/(ZaiOut view tree test root E S w)/'
change_conclusion ZamLambda '/^(check ZamLambda$/,/^(/s/(McPrefix (view S) (view E))/(McPrefix (view E) (view S))/'
change_conclusion ZamReduced '/^(check ZamReduced$/,/^(/s/(KSort (UvSucc UvZero))/KTop/'
change_conclusion ZamIdentity '/^(check ZamIdentity$/,/^(/s/(ZaiHead D G x (KSort i))/(ZaiHead D G x (KSort (UvSucc i)))/'
change_conclusion ZamDispatch '/^(check ZamDispatch$/,/^(/s/(ZaiValid D p atoms table) T idx/(ZaiValid D p atoms (fn s BiI (table (BiS s)))) T idx/'
change_conclusion ZamRecursive '/^(check ZamRecursive$/,/^(/s/(mem (KDen M x0 env) (KDen M t0 env))/(mem (KDen M t0 env) (KDen M x0 env))/'
change_conclusion ZanBoot '/^(check ZanBoot$/,/^(/s/(McHeadAt (view S) x) y/(McTypeAt (view S) x) y/'
change_conclusion ZanCarry '/^(check ZanCarry$/,/^(/s/(Q (tree E t))/(Q (tree E McZero))/'
change_conclusion ZanPointer '/^(check ZanPointer$/,/^(/s/(McHeadAt S t)/(McTypeAt S t)/'
change_conclusion ZanRead '/^(check ZanRead$/,/^(/s/(Q h mid (h (ptr i)))/(Q h b (h (ptr i)))/'
change_conclusion ZanGrow '/^(check ZanGrow$/,/^(/s/(P t depth h b G n v)/(P t depth h b G n t)/'
change_conclusion ZanMove '/^(check ZanMove$/,/^(/s/(ZanSaved view tree head trace next E x y)/(ZanSaved view tree head trace past E x y)/'
change_conclusion ZanEdit '/^(check ZanEdit$/,/^(/s/(ZanCache view tree head trace E next)/(ZanCache view tree head trace E past)/'
change_conclusion ZanPost '/^(check ZanPost$/,/^(/s/(next x i F j G k y)/(next x i F k G j y)/'
change_conclusion ZanPost '/^(check ZanPost$/,/^(/s/(BiSame (tree G v) (tree E v))/(BiSame (tree G v) (tree E t))/'
change_conclusion ZanHistory '/^(check ZanHistory$/,/^(/s/(past x d A a B b y)/(past x d B a A b y)/'
change_conclusion ZanHistory '/^(check ZanHistory$/,/^(/s/(McPointer McHeadAt (view S) x y)/(McPointer McTypeAt (view S) x y)/'
change_conclusion ZanHistory '/^(check ZanHistory$/,/^(/s/(tree B y) (tree S y)/(tree B x) (tree S y)/'
change_conclusion ZanLookup '/^(check ZanLookup$/,/^(/s/(CxExit G n v S mid memo)/(CxExit G n v S b memo)/'
change_conclusion ZanHit '/^(check ZanHit$/,/^(/s/(past t d A a B k v)/(past t d A k B a v)/'
change_conclusion ZanHit '/^(check ZanHit$/,/^(/s/(trace t depth S b G n v)/(trace t depth S b G n t)/'
change_conclusion ZanEvidence '/^(check ZanEvidence$/,/^(/s/head levels t S b G n w/head levels t G b S n w/'
change_conclusion ZanSort '/^(check ZanSort$/,/^(/s/(W KNil x (KSort (levels w)))/(W KNil (KSort (levels w)) x)/'
change_conclusion ZaoLift '/^(check ZaoLift$/,/^(/s/(P t depth h b H n v)/(P t depth H b h n v)/'
change_conclusion ZaoInduct '/^(check ZaoInduct$/,/^(/s/(post t depth h b H n v)/(post t depth h n H b v)/'
change_conclusion ZaoCases '/^(check ZaoCases$/,/^(/s/(Q S mid memo)/(Q S b memo)/'
change_conclusion ZaoLeaf '/^(check ZaoLeaf$/,/^(/s/(tree S t) (tree G v)/(tree S t) (tree G t)/'
change_conclusion ZaoBeta '/^(check ZaoBeta$/,/^(/s/(BiLt (FxFive (idx t)) (len L))/(BiLt (FxFive (idx t)) (len H))/'
change_conclusion ZaoLet '/^(check ZaoLet$/,/^(/s/(len L))/(len h))/'
change_conclusion ZaoEdit '/^(check ZaoEdit$/,/^(/s/(McOne McW t v)/(McOne McI t v)/'
change_conclusion ZaoStart '/^(check ZaoStart$/,/^(/s/origin origin ZanEmpty/origin origin trace/'
change_conclusion ZaoRecord '/^(check ZaoRecord$/,/^(/s/ZanAdd prev t d A a E b v/ZanAdd prev t d A a H b v/'
change_conclusion ZaoSilence '/^(check ZaoSilence$/,/^(/s/origin E past/origin E ZanEmpty/'
change_conclusion ZaoInitial '/^(check ZaoInitial$/,/^(/s/origin S ZanEmpty/origin S head/'
change_conclusion ZaoPublish '/^(check ZaoPublish$/,/^(/s/(good (tree S t) (tree G v))/(good (tree S t) (tree G t))/'
change_conclusion ZaoResume '/^(check ZaoResume$/,/^(/s/origin G next/origin H next/'
change_conclusion ZaoWarm '/^(check ZaoWarm$/,/^(/s/(tree G v)/(tree G t)/'
change_conclusion ZaoAccess '/^(check ZaoAccess$/,/^(/s/McPointer McHeadAt/McPointer McTypeAt/'
change_conclusion ZaoSort '/^(check ZaoSort$/,/^(/s/(KSort (levels w))/(KSort (levels t))/'
change_conclusion ZaoQuote '/^(check ZaoQuote$/,/^(/s/(J I) (W KNil x y)/(J I) (W KNil y x)/'
change_conclusion ZaoIndexBoot '/^(check ZaoIndexBoot$/,/^(/s/ZaoIndex view lo tree head good origin/ZaoIndex view lo tree head (fn X BiT Y BiT (good Y X)) origin/'
change_conclusion ZaoBinding '/^(check ZaoBinding$/,/^(/s/(replace y x BiZ BiZ/(replace x y BiZ BiZ/'
change_conclusion ZaoApplication '/^(check ZaoApplication$/,/^(/s/(ZaoQuiet view lo F H)/(ZaoQuiet view lo S H)/'
change_conclusion ZaoApplication '/^(check ZaoApplication$/,/^(/s/(mark x (BiS d) S mid F k f)/(mark x (BiS d) S mid H k f)/'
change_conclusion ZaoRun '/^(check ZaoRun$/,/^(/s/(good (tree S t) (tree G v))/(good (tree G v) (tree S t))/'
change_conclusion ZaoRun '/^(check ZaoRun$/,/^(/s/origin G next/origin G past/'
change_conclusion ZaoFrame '/^(check ZaoFrame$/,/^(/s/(word Pk10)/(word Pk11)/'
change_conclusion ZaoSound '/^(check ZaoSound$/,/^(/s/(W KNil x (KSort (levels w)))/(W KNil (KSort (levels w)) x)/'
change_conclusion ZaoSound '/^(check ZaoSound$/,/^(/s/(mark t BiZ S b G n u)/(mark t BiZ S n G b u)/'
change_conclusion ZapHistory '/^(check ZapHistory$/,/^(/s/origin S past/origin S ZanEmpty/'
change_conclusion ZapHistory '/^(check ZapHistory$/,/^(/s/(ZanLog view lo head/(ZanLog view lo mark/'
change_conclusion ZapInit '/^(check ZapInit$/,/^(/s/(P S)))))/(P origin)))))/'
change_conclusion ZapNext '/^(check ZapNext$/,/^(/s/(P G)))))/(P S)))))/'
change_conclusion ZapSort '/^(check ZapSort$/,/^(/s/(KSort (levels w))/(KSort (levels t))/'
change_conclusion ZapSort '/^(check ZapSort$/,/^(/s/(path G)/(path S)/'
change_conclusion ZapRead '/^(check ZapRead$/,/^(/s/(tree A t) (tree B v)/(tree A t) (tree S v)/'
change_conclusion ZapRead '/^(check ZapRead$/,/^(/s/(head t d A a B b v)/(head t d A b B a v)/'
change_conclusion ZapRead '/^(check ZapRead$/,/^(/s/(let i (FxFive (idx t))/(let i (FsSix (idx t))/'
change_conclusion ZapSound '/^(check ZapSound$/,/^(/s/(W KNil x (KSort (levels w)))/(W KNil (KSort (levels w)) x)/'
change_conclusion ZapSound '/^(check ZapSound$/,/^(/s/(ZapPath view lo head origin mark G)/(ZapPath view lo head origin mark S)/'
change_conclusion ZaqRecursive '/^(check ZaqRecursive$/,/^(/s/(mem (KDen M x0 env) (KDen M t0 env))/(mem (KDen M t0 env) (KDen M x0 env))/'
change_conclusion ZaqBinder '/^(check ZaqBinder$/,/^(/s/(And (hist E)/(And (hist S)/'
change_conclusion ZaqBinder '/^(check ZaqBinder$/,/^(/s/ZakPost view tree test T root S E w/ZakPost view tree test T root S E x/'
change_conclusion ZaqLambda '/^(check ZaqLambda$/,/^(/s/(And (hist E)/(And (hist T)/'
change_conclusion ZaqLambda '/^(check ZaqLambda$/,/^(/s/ZakPost view tree test T root S E w/ZakPost view tree test T root S E y/'
change_conclusion ZaqTravel '/^(check ZaqTravel$/,/^(/s/(hist S) (hist E)/(hist E) (hist S)/'
change_conclusion ZaqCombine '/^(check ZaqCombine$/,/^(/s/(And (mark root depth S budget E r w) (hist S))/(And (mark root depth S budget E r w) (hist E))/'
change_conclusion ZaqCombine '/^(check ZaqCombine$/,/^(/s/(ZaiOut view tree test root S E w)/(ZaiOut view tree test root E S w)/'
change_conclusion ZaqRoot '/^(check ZaqRoot$/,/^(/s/(And (mark t d S b E n v) (ZapPath/(And (mark t d S n E b v) (ZapPath/'
change_conclusion ZaqRoot '/^(check ZaqRoot$/,/^(/s/ZapPath view hs head S active S/ZapPath view hs head S active E/'
change_conclusion ZaqStart '/^(check ZaqStart$/,/^(/s/McPointer McHeadAt (view S) x y/McPointer McTypeAt (view S) x y/'
change_conclusion ZaqStart '/^(check ZaqStart$/,/^(/s/McPointer McHeadAt (view S) x y/McPointer McHeadAt (view S) y x/'
change_conclusion ZaqDispatch '/^(check ZaqDispatch$/,/^(/s/ZaqMark mark hist/ZaqMark head hist/'
change_conclusion ZaqDispatch '/^(check ZaqDispatch$/,/^(/s/len view lo hi state quote max pick node arm/len view hi lo state quote max pick node arm/'
change_conclusion ZaqRecursive '/^(check ZaqRecursive$/,/^(/s/(I KNil x0 t0)/(I KNil t0 x0)/'
change_conclusion ZarRecursive '/^(check ZarRecursive$/,/^(/s/(mem (KDen M x0 env) (KDen M t0 env))/(mem (KDen M t0 env) (KDen M x0 env))/'
change_conclusion ZarRecursive '/^(check ZarRecursive$/,/^(/s/(I KNil x0 t0)/(I KNil t0 x0)/'
change_conclusion ZasBinder '/^(check ZasBinder$/,/^(/s/ZakPrep (view A) (view C)/ZakPrep (view B) (view C)/'
change_conclusion ZasBinder '/^(check ZasBinder$/,/^(/s/ZakPrep (view F) (view H)/ZakPrep (view F) (view G)/'
change_conclusion ZasBinding '/^(check ZasBinding$/,/^(/s/(And (lo G)/(And (lo S)/'
change_conclusion ZasBinding '/^(check ZasBinding$/,/^(/s/(McLive (view G) v)/(McLive (view G) t)/'
change_conclusion ZasBinding '/^(check ZasBinding$/,/^(/s/(ZakPrep (view S) (view G))/(ZakPrep (view G) (view S))/'
change_conclusion ZasApplication '/^(check ZasApplication$/,/^(/s/(And (lo G)/(And (lo S)/'
change_conclusion ZasApplication '/^(check ZasApplication$/,/^(/s/(McLive (view G) v)/(McLive (view S) v)/'
change_conclusion ZasApplication '/^(check ZasApplication$/,/^(/s/(ZakPrep (view S) (view G))/(ZakPrep (view S) (view S))/'
change_conclusion ZasRun '/^(check ZasRun$/,/^(/s/(And (lo G)/(And (lo S)/'
change_conclusion ZasRun '/^(check ZasRun$/,/^(/s/(McLive (view G) v)/(McLive (view S) t)/'
change_conclusion ZasRun '/^(check ZasRun$/,/^(/s/(ZakPrep (view S) (view G))/(ZakPrep (view G) (view G))/'
change_conclusion ZasChange '/^(check ZasChange$/,/^(/s/(McLive (view G) y)/(McLive (view H) y)/'
change_conclusion ZasChange '/^(check ZasChange$/,/^(/s/McPointer McHeadAt/McPointer McTypeAt/'
change_conclusion ZasChange '/^(check ZasChange$/,/^(/s/(addr H (FsSix (idx t)))/(addr H (FxFive (idx t)))/'
change_conclusion ZasReads '/^(check ZasReads$/,/^(/s/(lo B)/(lo A)/'
change_conclusion ZasReads '/^(check ZasReads$/,/^(/s/(view A) (view B)/(view B) (view A)/'
change_conclusion ZasReads '/^(check ZasReads$/,/^(/s/site t A j B l u/site u A j B l t/'
change_conclusion ZasDispatch '/^(check ZasDispatch$/,/^(/s/site t A j B l u/site t A l B j u/'
change_conclusion ZasDispatch '/^(check ZasDispatch$/,/^(/s/ZarFields view lo tree/ZasFields view lo tree/'
change_conclusion ZasDispatch '/^(check ZasDispatch$/,/^(/s/ZasFields view lo tree word idx addr len max pick slot node head mark/ZasFields view lo tree word idx addr len max pick slot node mark head/'
change_conclusion ZasRecursive '/^(check ZasRecursive$/,/^(/s/(mem (KDen M x0 env) (KDen M t0 env))/(mem (KDen M t0 env) (KDen M x0 env))/'
change_conclusion ZasRecursive '/^(check ZasRecursive$/,/^(/s/(I KNil x0 t0)/(I KNil t0 x0)/'
change_conclusion ZatStart '/^(check ZatStart$/,/^(/s/(lo A)/(lo B)/'
change_conclusion ZatStart '/^(check ZatStart$/,/^(/s/levels t A j B l u/levels t B j A l u/'
change_conclusion ZatChoice '/^(check ZatChoice$/,/^(/s/(McLive (view H) w)/(McLive (view G) w)/'
change_conclusion ZatChoice '/^(check ZatChoice$/,/^(/s/(McSyntax (McRow (view H) w))/(McSyntax (McRow (view H) u))/'
change_conclusion ZatBinder '/^(check ZatBinder$/,/^(/s/ZasLinks view lo tree word idx addr len max pick slot node infer head/ZasLinks view lo tree word idx addr len max pick slot node head infer/'
change_conclusion ZatBinder '/^(check ZatBinder$/,/^(/s/ZasLinks view lo tree word idx addr len max pick slot node infer head/ZasLinks view lo tree word idx addr len slot pick max node infer head/'
change_conclusion ZatDispatch '/^(check ZatDispatch$/,/^(/s/ZasFields view lo tree/ZatFields view lo tree/'
change_conclusion ZatDispatch '/^(check ZatDispatch$/,/^(/s/ZatFields view lo tree word idx addr len max pick slot node head mark/ZatFields view lo tree word idx addr len max pick slot node mark head/'
change_conclusion ZatDispatch '/^(check ZatDispatch$/,/^(/s/(KzSeen view E w)/(KzSeen view S w)/'
change_conclusion ZatRecursive '/^(check ZatRecursive$/,/^(/s/(mem (KDen M x0 env) (KDen M t0 env))/(mem (KDen M t0 env) (KDen M x0 env))/'
change_conclusion ZatRecursive '/^(check ZatRecursive$/,/^(/s/(I KNil x0 t0)/(I KNil t0 x0)/'
change_conclusion ZauDispatch '/^(check ZauDispatch$/,/^(/s/ZauLayer view lo tree word idx addr len max pick slot node head mark/ZauLayer view lo tree word idx addr len max pick slot node mark head/'
change_conclusion ZauDispatch '/^(check ZauDispatch$/,/^(/s/(BiNat d) (mark t d S b E n w)/(BiNat b) (mark t d S b E n w)/'
change_conclusion ZauDispatch '/^(check ZauDispatch$/,/^(/s/(BiNat d) (mark t d S b E n w)/(BiNat d) (mark t d S n E b w)/'
change_conclusion ZauRecursive '/^(check ZauRecursive$/,/^(/s/(mem (KDen M x0 env) (KDen M t0 env))/(mem (KDen M t0 env) (KDen M x0 env))/'
change_conclusion ZauRecursive '/^(check ZauRecursive$/,/^(/s/(I KNil x0 t0)/(I KNil t0 x0)/'
change_conclusion ZauRecursive '/^(check ZauRecursive$/,/^(/s/(mark root depth S budget E r w)/(mark root depth S r E budget w)/'
change_conclusion ZauRecursive '/^(check ZauRecursive$/,/^(/s/(ZauFields view lo tree word idx addr len max pick slot source head mark/(ZauFields view lo tree word idx addr len max pick slot source head hot/'
change_conclusion ZavBack '/^(check ZavBack$/,/^(/s/(lo H) (lo F)/(lo F) (lo H)/'
change_conclusion ZavBack '/^(check ZavBack$/,/^(/s/(lo I) (lo J)/(lo J) (lo I)/'
change_conclusion ZavExit '/^(check ZavExit$/,/^(/s/(lo F)/(lo H)/'
change_conclusion ZavExit '/^(check ZavExit$/,/^(/s/(node k d y I i J j w) (lo J)/(node k d y I i J j w) (lo I)/'
change_conclusion ZavBounds '/^(check ZavBounds$/,/^(/s/(len S)/(len E)/'
change_conclusion ZavBounds '/^(check ZavBounds$/,/^(/s/(BiS (BiS (idx root)))/(BiS (idx root))/'
change_conclusion ZavPi '/^(check ZavPi$/,/^(/s/word Pk8/word Pk9/'
change_conclusion ZavPi '/^(check ZavPi$/,/^(/s/(Not (KzLeaf word k))/(KzLeaf word k)/'
change_conclusion ZavLam '/^(check ZavLam$/,/^(/s/word Pk9/word Pk8/'
change_conclusion ZavLam '/^(check ZavLam$/,/^(/s/(Not (KzLeaf word k))/(KzLeaf word k)/'
change_conclusion ZavKids '/^(check ZavKids$/,/^(/s/(F (BiS (BiS j)))/(F (BiS j))/'
change_conclusion ZavKids '/^(check ZavKids$/,/^(/s/(Not (KzLeaf word (F j)))/(Not (KzLeaf word (F (BiS j))))/'
change_conclusion ZavFetch '/^(check ZavFetch$/,/^(/s/(ZavReads view lo/(ZavReads view hi/'
change_conclusion ZavFetch '/^(check ZavFetch$/,/^(/s/(ZyCouple live addr len hi state)/(ZyCouple live addr len state hi)/'
change_conclusion ZavClassify '/^(check ZavClassify$/,/^(/s/(lo S) (ZfAll (view S))/(hi S) (ZfAll (view S))/'
change_conclusion ZavClassify '/^(check ZavClassify$/,/^(/s/(hi G) (ZfAll (view G))/(state G) (ZfAll (view G))/'
change_conclusion ZavRight '/^(check ZavRight$/,/^(/s/(BiS (BiS (idx root)))/(BiS (idx root))/'
change_conclusion ZavRight '/^(check ZavRight$/,/^(/s/(word Pk3)/(word Pk9)/'
change_conclusion ZavLocal '/^(check ZavLocal$/,/^(/s/(McLive (view S) y)/(McLive (view E) y)/'
change_conclusion ZavLocal '/^(check ZavLocal$/,/^(/s/(McSyntax (McRow (view S) y))/(McSyntax (McRow (view S) x))/'
change_conclusion ZavAll '/^(check ZavAll$/,/^(/s/(McLive (view F) x)/(McLive (view origin) x)/'
change_conclusion ZavAll '/^(check ZavAll$/,/^(/s/(McWordEq x McZero)/(McWordEq x (word Pk3))/'
change_conclusion ZavAll '/^(check ZavAll$/,/^(/s/(McRow (view F) x)/(McRow (view F) McZero)/'
change_conclusion ZavKeep '/^(check ZavKeep$/,/^(/s/McPrefix (view F) (view H)/McPrefix (view H) (view F)/'
change_conclusion ZavKeep '/^(check ZavKeep$/,/^(/s/(KzSeen view H t)/(KzSeen view H McZero)/'
change_conclusion ZavOpenExit '/^(check ZavOpenExit$/,/^(/s/CxExit H c w G r u/CxExit H c u G r w/'
change_conclusion ZavOpenExit '/^(check ZavOpenExit$/,/^(/s/ZarTrail view lo F H/ZarTrail view lo H F/'
change_conclusion ZavOpenStep '/^(check ZavOpenStep$/,/^(/s/KzSubset rec (ZavOpenSpec view lo)/KzSubset (ZavOpenSpec view lo) rec/'
change_conclusion ZavOpenStep '/^(check ZavOpenStep$/,/^(/s/KzSubset (RzStep word idx addr len node rec)/KzSubset (LxStep word idx addr len node rec)/'
change_conclusion ZavOpen '/^(check ZavOpen$/,/^(/s/KzSeen view N z/KzSeen view C z/'
change_conclusion ZavOpen '/^(check ZavOpen$/,/^(/s/y a C m N n z/y a C n N m z/'
change_conclusion ZavFresh '/^(check ZavFresh$/,/^(/s/KzSeen view C a/KzSeen view B a/'
change_conclusion ZavFresh '/^(check ZavFresh$/,/^(/s/KzSeen view C a/KzSeen view C x/'
change_conclusion ZavBody '/^(check ZavBody$/,/^(/s/(KzSeen view N z)/(KzSeen view C z)/'
change_conclusion ZavBody '/^(check ZavBody$/,/^(/s/(KzSeen view N z)/(KzSeen view N y)/'
change_conclusion ZavBody '/^(check ZavBody$/,/^(/s/(ZauAt view lo mark infer (BiS depth))/(ZauAt view lo mark infer depth)/'
change_conclusion ZavBinder '/^(check ZavBinder$/,/^(/s/XzArg idx addr S root/XzFun idx addr S root/'
change_conclusion ZavBinder '/^(check ZavBinder$/,/^(/s/(ZauAt view lo mark infer (BiS depth))/(ZauAt view lo mark infer depth)/'
change_conclusion ZavBinder '/^(check ZavBinder$/,/^(/s/(ZauLinks view lo tree/(ZavLinks view lo tree/'
change_conclusion ZavLambda '/^(check ZavLambda$/,/^(/s/XzArg idx addr S root/XzFun idx addr S root/'
change_conclusion ZavLambda '/^(check ZavLambda$/,/^(/s/(ZauAt view lo mark infer (BiS depth))/(ZauAt view lo mark infer depth)/'
change_conclusion ZavLambda '/^(check ZavLambda$/,/^(/s/(ZauLamLinks view lo tree/(ZavLamLinks view lo tree/'
change_conclusion ZavStep '/^(check ZavStep$/,/^(/s/McPrefix (view S) (view E)/McPrefix (view E) (view S)/'
change_conclusion ZavStep '/^(check ZavStep$/,/^(/s/(KzSeen view S root)/(KzSeen view E root)/'
change_conclusion ZavStep '/^(check ZavStep$/,/^(/s/depth budget mid/depth mid budget/'
change_conclusion ZavStep '/^(check ZavStep$/,/^(/s/root depth k x y S mid/root depth k y x S mid/'
change_conclusion ZavRecursive '/^(check ZavRecursive$/,/^(/s/(mem (KDen M x0 env) (KDen M t0 env))/(mem (KDen M t0 env) (KDen M x0 env))/'
change_conclusion ZavRecursive '/^(check ZavRecursive$/,/^(/s/(I KNil x0 t0)/(I KNil t0 x0)/'
change_conclusion ZavRecursive '/^(check ZavRecursive$/,/^(/s/(mark root depth S budget E r w)/(mark root depth S r E budget w)/'
change_conclusion ZavRecursive '/^(check ZavRecursive$/,/^(/s/slot source head mark/slot source head hot/'
change_conclusion ZavRecursive '/^(check ZavRecursive$/,/^(/s/(MrInf D KNil x0 t0)/(MrInf D KNil t0 x0)/'
change_conclusion ZawEdit '/^(check ZawEdit$/,/^(/s/(McLive U y)/(McLive U x)/'
change_conclusion ZawEdit '/^(check ZawEdit$/,/^(/s/(put McI x y)/(put McW x y)/'
change_conclusion ZawBlank '/^(check ZawBlank$/,/^(/s/McPointer McTypeAt U x y/McPointer McHeadAt U x y/'
change_conclusion ZawBlank '/^(check ZawBlank$/,/^(/s/(ZawLive S)/(ZawLive U)/'
change_conclusion ZawHead '/^(check ZawHead$/,/^(/s/(McLive U y)/(McLive S y)/'
change_conclusion ZawHead '/^(check ZawHead$/,/^(/s/McOne McW t v/McOne McI t v/'
change_conclusion ZawType '/^(check ZawType$/,/^(/s/(McLive U y)/(McLive U v)/'
change_conclusion ZawType '/^(check ZawType$/,/^(/s/(McLive S v)/(McLive S t)/'
change_conclusion ZawBoot '/^(check ZawBoot$/,/^(/s/McLive (view origin) y/McLive (view origin) x/'
change_conclusion ZawBoot '/^(check ZawBoot$/,/^(/s/McPointer McTypeAt/McPointer McHeadAt/'
change_conclusion ZawChange '/^(check ZawChange$/,/^(/s/(McLive (view G) y)/(McLive (view H) y)/'
change_conclusion ZawChange '/^(check ZawChange$/,/^(/s/McPointer McTypeAt/McPointer McHeadAt/'
change_conclusion ZawChange '/^(check ZawChange$/,/^(/s/(addr H (FsSix (idx t)))/(addr H (FxFive (idx t)))/'
change_conclusion ZawReach '/^(check ZawReach$/,/^(/s/McPointer McTypeAt (view H) x y/McPointer McHeadAt (view H) x y/'
change_conclusion ZawReach '/^(check ZawReach$/,/^(/s/McLive (view H) y/McLive (view origin) y/'
change_conclusion ZawReach '/^(check ZawReach$/,/^(/s/McLive (view H) y/McLive (view H) x/'
change_conclusion ZawApp '/^(check ZawApp$/,/^(/s/word Pk10/word Pk11/'
change_conclusion ZawApp '/^(check ZawApp$/,/^(/s/(Not (KzLeaf word k))/(KzLeaf word k)/'
change_conclusion ZawLet '/^(check ZawLet$/,/^(/s/word Pk11/word Pk10/'
change_conclusion ZawLet '/^(check ZawLet$/,/^(/s/(Not (KzLeaf word k))/(KzLeaf word k)/'
change_conclusion ZawOperands '/^(check ZawOperands$/,/^(/s/F (BiS (BiS i))/F (BiS i)/'
change_conclusion ZawOperands '/^(check ZawOperands$/,/^(/s/(F (BiS i))/(F i)/'
change_conclusion ZawOperands '/^(check ZawOperands$/,/^(/s/KzLeaf word (F i)/KzLeaf word (F (BiS i))/'
change_conclusion ZawHeadHit '/^(check ZawHeadHit$/,/^(/s/(Not (McWordEq memo McZero))/(McWordEq memo McZero)/'
change_conclusion ZawHeadHit '/^(check ZawHeadHit$/,/^(/s/(CxExit G n v S mid memo)/(CxExit G n v S mid t)/'
change_conclusion ZawHeadBound '/^(check ZawHeadBound$/,/^(/s/(len L)/(len G)/'
change_conclusion ZawHeadBound '/^(check ZawHeadBound$/,/^(/s/(FxFive (idx t))) w/(FxFive (idx w))) w/'
change_conclusion ZawHeadBound '/^(check ZawHeadBound$/,/^(/s/(KzSeen view L w)/(KzSeen view G w)/'
change_conclusion ZawHeadResume '/^(check ZawHeadResume$/,/^(/s/replace y x BiZ BiZ/replace y x Pk1 BiZ/'
change_conclusion ZawHeadResume '/^(check ZawHeadResume$/,/^(/s/rec z (BiS d) H j L m w/rec z (BiS d) F j L m w/'
change_conclusion ZawHeadResume '/^(check ZawHeadResume$/,/^(/s/ZakPrep (view S) (view F)/ZakPrep (view F) (view S)/'
change_conclusion ZawHeadBeta '/^(check ZawHeadBeta$/,/^(/s/(word Pk10)/(word Pk9)/'
change_conclusion ZawHeadBeta '/^(check ZawHeadBeta$/,/^(/s/(XzFun idx addr S t)/(XzArg idx addr S t)/'
change_conclusion ZawHeadBeta '/^(check ZawHeadBeta$/,/^(/s/rec t d x y/rec t d y x/'
change_conclusion ZawHeadReduce '/^(check ZawHeadReduce$/,/^(/s/(ZasLive (view X))/(ZfAll (view X))/'
change_conclusion ZawHeadReduce '/^(check ZawHeadReduce$/,/^(/s/(ZawHeadStrong view lo)/(ZawHeadPost view lo)/'
change_conclusion ZawHeadRun '/^(check ZawHeadRun$/,/^(/s/head t d S b G n v/head t d S n G b v/'
change_conclusion ZawHeadRun '/^(check ZawHeadRun$/,/^(/s/(KzSeen view S t)/(KzSeen view S v)/'
change_conclusion ZawHeadRun '/^(check ZawHeadRun$/,/^(/s/(lo G)/(lo S)/'
change_conclusion ZawHeadRun '/^(check ZawHeadRun$/,/^(/s/(McLive (view G) v)/(McLive (view G) t)/'
change_conclusion ZawHeadRun '/^(check ZawHeadRun$/,/^(/s/ZakPrep (view S) (view G)/ZakPrep (view G) (view S)/'
change_conclusion ZawLocal '/^(check ZawLocal$/,/^(/s/(And (lo E)/(And (lo S)/'
change_conclusion ZawLocal '/^(check ZawLocal$/,/^(/s/(McLive (view E) w)/(McLive (view S) w)/'
change_conclusion ZawLocal '/^(check ZawLocal$/,/^(/s/McRow (view E) w/McRow (view E) x/'
change_conclusion ZawLocal '/^(check ZawLocal$/,/^(/s/McPrefix (view S) (view E)/McPrefix (view E) (view S)/'
change_conclusion ZawSort '/^(check ZawSort$/,/^(/s/(And (lo E)/(And (lo S)/'
change_conclusion ZawSort '/^(check ZawSort$/,/^(/s/(McLive (view E) w)/(McLive (view S) w)/'
change_conclusion ZawSort '/^(check ZawSort$/,/^(/s/McRow (view E) w/McRow (view E) root/'
change_conclusion ZawSort '/^(check ZawSort$/,/^(/s/McPrefix (view S) (view E)/McPrefix (view E) (view S)/'
change_conclusion ZawBinder '/^(check ZawBinder$/,/^(/s/(BiNat depth)/(BiNat mid)/'
change_conclusion ZawBinder '/^(check ZawBinder$/,/^(/s/(XzArg idx addr S root)/(XzFun idx addr S root)/'
change_conclusion ZawBinder '/^(check ZawBinder$/,/^(/s/(ZauMark mark)/(ZauMark head)/'
change_conclusion ZawBinder '/^(check ZawBinder$/,/^(/s/(ZawFull view lo site)/site/'
change_conclusion ZawLambda '/^(check ZawLambda$/,/^(/s/(BiNat depth)/(BiNat mid)/'
change_conclusion ZawLambda '/^(check ZawLambda$/,/^(/s/(XzArg idx addr S root)/(XzFun idx addr S root)/'
change_conclusion ZawLambda '/^(check ZawLambda$/,/^(/s/(ZauMark mark)/(ZauMark head)/'
change_conclusion ZawLambda '/^(check ZawLambda$/,/^(/s/(ZawFull view lo site)/site/'
change_conclusion ZawPi '/^(check ZawPi$/,/^(/s/(And (lo E)/(And (lo S)/'
change_conclusion ZawPi '/^(check ZawPi$/,/^(/s/McLive (view E) w/McLive (view S) w/'
change_conclusion ZawPi '/^(check ZawPi$/,/^(/s/McRow (view E) w/McRow (view E) root/'
change_conclusion ZawPi '/^(check ZawPi$/,/^(/s/McPrefix (view S) (view E)/McPrefix (view E) (view S)/'
change_conclusion ZawLam '/^(check ZawLam$/,/^(/s/(And (lo E)/(And (lo S)/'
change_conclusion ZawLam '/^(check ZawLam$/,/^(/s/McLive (view E) w/McLive (view S) w/'
change_conclusion ZawLam '/^(check ZawLam$/,/^(/s/McRow (view E) w/McRow (view E) root/'
change_conclusion ZawLam '/^(check ZawLam$/,/^(/s/McPrefix (view S) (view E)/McPrefix (view E) (view S)/'
change_conclusion ZawCases '/^(check ZawCases$/,/^(/s/XzTag idx addr S root/XzFun idx addr S root/'
change_conclusion ZawCases '/^(check ZawCases$/,/^(/s/XzArg idx addr S root/XzArg idx addr E root/'
change_conclusion ZawCases '/^(check ZawCases$/,/^(/s/slot node infer head depth/slot node infer head (BiS depth)/'
change_conclusion ZawCases '/^(check ZawCases$/,/^(/s/ZawDone view lo S E w/ZawDone view lo S E root/'
change_conclusion ZawRun '/^(check ZawRun$/,/^(/s/(word (idx v)) v/v (word (idx v))/'
change_conclusion ZawRun '/^(check ZawRun$/,/^(/s/(BiNat depth)/(BiNat (BiS depth))/'
change_conclusion ZawRun '/^(check ZawRun$/,/^(/s/KzSeen view S root/KzSeen view E root/'
change_conclusion ZawRun '/^(check ZawRun$/,/^(/s/infer root depth S b E r w/infer root depth S r E b w/'
change_conclusion ZawRun '/^(check ZawRun$/,/^(/s/(lo E)/(lo S)/'
change_conclusion ZawRun '/^(check ZawRun$/,/^(/s/(KzSeen view E w)/(KzSeen view S w)/'
change_conclusion ZawRun '/^(check ZawRun$/,/^(/s/McPrefix (view S) (view E)/McPrefix (view E) (view S)/'
change_conclusion ZawDispatch '/^(check ZawDispatch$/,/^(/s/(ZauMark mark)/(ZauMark head)/'
change_conclusion ZawDispatch '/^(check ZawDispatch$/,/^(/s/(ZawFull view lo site)/site/'
change_conclusion ZawDispatch '/^(check ZawDispatch$/,/^(/s/ZawTrack view lo word idx addr len max pick slot node infer head/ZawTrack view lo word idx addr len max pick slot node head infer/'
change_conclusion ZawDispatch '/^(check ZawDispatch$/,/^(/s/head mark site p/head head site p/'
change_conclusion ZawGuard '/^(check ZawGuard$/,/^(/s/(lo E)/(lo H)/'
change_conclusion ZawGuard '/^(check ZawGuard$/,/^(/s/t v H b E c w/t v H b H c w/'
change_conclusion ZawSave '/^(check ZawSave$/,/^(/s/S E w/S E v/'
change_conclusion ZawSave '/^(check ZawSave$/,/^(/s/(KzSeen view H v)/(KzSeen view S v)/'
change_conclusion ZawSave '/^(check ZawSave$/,/^(/s/root v H c E r w/root v H r E c w/'
change_conclusion ZawObserve '/^(check ZawObserve$/,/^(/s/(ZawLive (view X))/(ZasLive (view X))/'
change_conclusion ZawObserve '/^(check ZawObserve$/,/^(/s/(ZfAll (view X))/(ZawLive (view X))/'
change_conclusion ZawHit '/^(check ZawHit$/,/^(/s/S E w/E S w/'
change_conclusion ZawHit '/^(check ZawHit$/,/^(/s/S budget E r w/S r E budget w/'
change_conclusion ZawHit '/^(check ZawHit$/,/^(/s/ZafMemo idx addr S/ZafMemo idx addr E/'
change_conclusion ZawFill '/^(check ZawFill$/,/^(/s/site t A j B l level/site level A j B l level/'
change_conclusion ZawFill '/^(check ZawFill$/,/^(/s/(ZawDone view lo S A t)/(ZawDone view lo A S t)/'
change_conclusion ZawReadSort '/^(check ZawReadSort$/,/^(/s/ZawRead view lo word idx addr len max head/ZawRead view lo word idx addr len BiZ head/'
change_conclusion ZawReadSort '/^(check ZawReadSort$/,/^(/s/(ZawHeadPost view lo)/head/'
change_conclusion ZawPrior '/^(check ZawPrior$/,/^(/s/(view S) (view N)/(view N) (view S)/'
change_conclusion ZawPrior '/^(check ZawPrior$/,/^(/s/view lo S F t/view lo S N t/'
change_conclusion ZawAlong '/^(check ZawAlong$/,/^(/s/(BiS depth)/depth/'
change_conclusion ZawAlong '/^(check ZawAlong$/,/^(/s/node infer head depth/node head infer depth/'
change_conclusion ZawAlong '/^(check ZawAlong$/,/^(/s/node infer head depth/node infer head (BiS depth)/'
change_conclusion ZawTracked '/^(check ZawTracked$/,/^(/s/(BiNat d)/(BiNat (BiS d))/'
change_conclusion ZawTracked '/^(check ZawTracked$/,/^(/s/slot node infer head/slot node head infer/'
change_conclusion ZawPhysical '/^(check ZawPhysical$/,/^(/s/(infer t d S b E r w)/(infer t d S r E b w)/'
change_conclusion ZawPhysical '/^(check ZawPhysical$/,/^(/s/KzSeen view E w/KzSeen view E t/'
change_conclusion ZawPhysical '/^(check ZawPhysical$/,/^(/s/(lo E)/(lo S)/'
change_conclusion ZawPhysical '/^(check ZawPhysical$/,/^(/s/McPrefix (view S) (view E)/McPrefix (view E) (view S)/'
change_conclusion ZawPhysical '/^(check ZawPhysical$/,/^(/s/(BiNat d)/(BiNat (BiS d))/'
change_conclusion ZawPhysical '/^(check ZawPhysical$/,/^(/s/(KzSeen view S t)/(KzSeen view S w)/'
change_conclusion ZawRecursive '/^(check ZawRecursive$/,/^(/s/(mem (KDen M x0 env) (KDen M t0 env))/(mem (KDen M t0 env) (KDen M x0 env))/'
change_conclusion ZawRecursive '/^(check ZawRecursive$/,/^(/s/(mark root depth S budget E r w)/(mark root depth S r E budget w)/'
change_conclusion ZawRecursive '/^(check ZawRecursive$/,/^(/s/slot source head mark/slot source head hot/'
change_conclusion ZawRecursive '/^(check ZawRecursive$/,/^(/s/(MrInf D KNil x0 t0)/(MrInf D KNil t0 x0)/'
change_conclusion ZawRecursive '/^(check ZawRecursive$/,/^(/s/ZawSite view tree head hot/ZawSite view tree hot head/'
change_conclusion ZaxDepth '/^(check ZaxDepth$/,/^(/s/HmHeadLimit d b mid/HmHeadLimit b d mid/'
change_conclusion ZaxDepth '/^(check ZaxDepth$/,/^(/s/(BiNat d)/(BiNat mid)/'
change_conclusion ZaxLet '/^(check ZaxLet$/,/^(/s/(lo H)/(lo S)/'
change_conclusion ZaxLet '/^(check ZaxLet$/,/^(/s/(F (BiS (BiS i))) (F (BiS i))/(F (BiS i)) (F (BiS (BiS i)))/'
change_conclusion ZaxLet '/^(check ZaxLet$/,/^(/s/S mid H j z/S j H mid z/'
change_conclusion ZaxBeta '/^(check ZaxBeta$/,/^(/s/(KzSeen view S (XzFun idx addr S t))/(KzSeen view F (XzFun idx addr S t))/'
change_conclusion ZaxBeta '/^(check ZaxBeta$/,/^(/s/(XzArg idx addr S t)/(XzArg idx addr F t)/'
change_conclusion ZaxBeta '/^(check ZaxBeta$/,/^(/s/(lo H)/(lo F)/'
change_conclusion ZaxBeta '/^(check ZaxBeta$/,/^(/s/KzSeen view H z/KzSeen view H f/'
change_conclusion ZaxHead '/^(check ZaxHead$/,/^(/s/(ZawHeadStrong view lo)/(ZawHeadPost view lo)/'
change_conclusion ZaxHead '/^(check ZaxHead$/,/^(/s/ZarData p atoms table view lo tree head mark/ZarData p atoms table view lo tree mark head/'
change_conclusion ZaxHead '/^(check ZaxHead$/,/^(/s/ZaxData p atoms table view lo tree head mark/ZaxData p atoms table view lo tree mark head/'
change_conclusion ZaxPhysical '/^(check ZaxPhysical$/,/^(/s/ZarNodes view lo source/ZarNodes view hi source/'
change_conclusion ZaxPhysical '/^(check ZaxPhysical$/,/^(/s/ZatRow view source/ZatRow view actual/'
change_conclusion ZaxPhysical '/^(check ZaxPhysical$/,/^(/s/ZawHeadStrong view lo/ZawHeadPost view lo/'
change_conclusion ZaxRecursive '/^(check ZaxRecursive$/,/^(/s/(mem (KDen M x0 env) (KDen M t0 env))/(mem (KDen M t0 env) (KDen M x0 env))/'
change_conclusion ZaxRecursive '/^(check ZaxRecursive$/,/^(/s/(mark root depth S budget E r w)/(mark root depth S r E budget w)/'
change_conclusion ZaxRecursive '/^(check ZaxRecursive$/,/^(/s/ZaxData p atoms table view lo tree head hot/ZaxData p atoms table view lo tree head mark/'
change_conclusion ZayNonzero '/^(check ZayNonzero$/,/^(/s/(Not (McWordEq root McZero))/(McWordEq root McZero)/'
change_conclusion ZayRoom '/^(check ZayRoom$/,/^(/s/BiLt Pk11/BiLt (BiS Pk11)/'
change_conclusion ZayRange '/^(check ZayRange$/,/^(/s/JwRange word idx (BiS Pk11)/JwRange word idx Pk11/'
change_conclusion ZayDecode '/^(check ZayDecode$/,/^(/s/JwRange word idx (BiS Pk11)/JwRange word idx Pk11/'
change_conclusion ZaySeparate '/^(check ZaySeparate$/,/^(/s/(lo S) (KzSeen view S root)/(lo S) (KzSeen view origin root)/'
change_conclusion ZayWrite '/^(check ZayWrite$/,/^(/s/(BiLt (FxFive (idx t))/(BiLe (FxFive (idx t))/'
change_conclusion ZayWrite '/^(check ZayWrite$/,/^(/s/(addr h (FxFive (idx t)))/(addr h (FxFive (idx v)))/'
change_conclusion ZayWrite '/^(check ZayWrite$/,/^(/s/(P h)/(P origin)/'
change_conclusion ZaySave '/^(check ZaySave$/,/^(/s/(P H) (P E)/(P S) (P E)/'
change_conclusion ZayLocal '/^(check ZayLocal$/,/^(/s/(KzSeen view S y)/(KzSeen view S x)/'
change_conclusion ZaySort '/^(check ZaySort$/,/^(/s/(P E)/(P S)/'
change_conclusion ZayHit '/^(check ZayHit$/,/^(/s/(Not (McWordEq (ZafMemo idx addr S root) McZero))/(McWordEq (ZafMemo idx addr S root) McZero)/'
change_conclusion ZayReadSort '/^(check ZayReadSort$/,/^(/s/(P S) (P G)/(P G) (P S)/'
change_conclusion ZayAlong '/^(check ZayAlong$/,/^(/s/ZayAt view lo P infer (BiS depth)/ZayAt view lo P infer depth/'
change_conclusion ZayAlong '/^(check ZayAlong$/,/^(/s/node infer head depth/node head infer depth/'
change_conclusion ZayResume '/^(check ZayResume$/,/^(/s/(P H) (P L)/(P F) (P L)/'
change_conclusion ZayHead '/^(check ZayHead$/,/^(/s/(FxFive (idx t))/(FxFive (idx v))/'
change_conclusion ZayHead '/^(check ZayHead$/,/^(/s/(P S) (P G)/(P G) (P S)/'
change_conclusion ZayPi '/^(check ZayPi$/,/^(/s/(P S)/(lo S)/'
change_conclusion ZayPi '/^(check ZayPi$/,/^(/s/(P E)/(P S)/'
change_conclusion ZayLam '/^(check ZayLam$/,/^(/s/(P S)/(lo S)/'
change_conclusion ZayLam '/^(check ZayLam$/,/^(/s/(P E)/(P S)/'
change_conclusion ZayLength '/^(check ZayLength$/,/^(/s/BiLe (len X) max/BiLe max (len X)/'
change_conclusion ZayLength '/^(check ZayLength$/,/^(/s/BiLe limit max/BiLe max limit/'
change_conclusion ZayCases '/^(check ZayCases$/,/^(/s/ZayPair view lo P word/ZayPair view lo lo word/'
change_conclusion ZayCases '/^(check ZayCases$/,/^(/s/(P S)/(P E)/'
change_conclusion ZayRun '/^(check ZayRun$/,/^(/s/(ZayAt view lo P infer depth)/(ZayAt view lo lo infer depth)/'
change_conclusion ZayRun '/^(check ZayRun$/,/^(/s/(ZadNodes P word node)/(ZadNodes lo word node)/'
change_conclusion ZayRun '/^(check ZayRun$/,/^(/s/(BiNat d) (ZawAt/(BiNat (BiS d)) (ZawAt/'
change_conclusion ZayHistory '/^(check ZayHistory$/,/^(/s/(P E)/(P S)/'
change_conclusion ZayHistory '/^(check ZayHistory$/,/^(/s/(ZacNodes lo word source P)/(ZacNodes hi word source P)/'
change_conclusion ZayHistory '/^(check ZayHistory$/,/^(/s/(ZacCalls lo (ZxFresh/(ZacCalls hi (ZxFresh/'
change_conclusion ZayHistory '/^(check ZayHistory$/,/^(/s/(infer root depth S budget E r w)/(infer root depth S r E budget w)/'
change_conclusion ZayRecursive '/^(check ZayRecursive$/,/^(/s/(mem (KDen M x0 env) (KDen M t0 env))/(mem (KDen M t0 env) (KDen M x0 env))/'
change_conclusion ZayRecursive '/^(check ZayRecursive$/,/^(/s/(mark root depth S budget E r w)/(mark root depth S r E budget w)/'
change_conclusion ZayRecursive '/^(check ZayRecursive$/,/^(/s/source origin S)/source origin E)/'
change_conclusion ZazEmpty '/^(check ZazEmpty$/,/^(/s/(BiLt j L)/(BiLe j L)/'
change_conclusion ZazEmpty '/^(check ZazEmpty$/,/^(/s/(FbAt ptr origin j)/(origin j)/'
change_conclusion ZazWidth '/^(check ZazWidth$/,/^(/s/(BiLe (BiS (BiS Pk11)) L)/(BiLe (BiS Pk11) L)/'
change_conclusion ZazWidth '/^(check ZazWidth$/,/^(/s/JwRange word idx (BiS (BiS (BiS Pk11)))/JwRange word idx (BiS (BiS (BiS (BiS Pk11))))/'
change_conclusion ZazLift '/^(check ZazLift$/,/^(/s/(BiLt j L)/(BiLt j slot)/'
change_conclusion ZazLift '/^(check ZazLift$/,/^(/s/(A (view F) (FbAt ptr F))/(A (view F) (FbAt ptr H))/'
change_conclusion ZazLift '/^(check ZazLift$/,/^(/s/(B (view H) (FbAt ptr H))/(B (view H) (FbAt ptr F))/'
change_conclusion ZazLift '/^(check ZazLift$/,/^(/s/(B (view H) (FbAt ptr H))/(B (view F) (FbAt ptr H))/'
change_conclusion ZazIdentity '/^(check ZazIdentity$/,/^(/s/EzCopy D L D/EzCopy D (BiS L) D/'
change_conclusion ZazCopy '/^(check ZazCopy$/,/^(/s/EzCopy D L F/EzCopy F L D/'
change_conclusion ZazStore '/^(check ZazStore$/,/^(/s/FvStore D L h v T/FvStore D L h v G/'
change_conclusion ZazNonempty '/^(check ZazNonempty$/,/^(/s/McWordEq p McZero/McWordEq v McZero/'
change_conclusion ZazTransfer '/^(check ZazTransfer$/,/^(/s/ZazFull L log S E/ZazFull L log S B/'
change_conclusion ZazMove '/^(check ZazMove$/,/^(/s/ZazReady L D log S E/ZazReady L B log S E/'
change_conclusion ZazHit '/^(check ZazHit$/,/^(/s/(Not (McWordEq (B h) McZero))/(McWordEq (B h) McZero)/'
change_conclusion ZazBefore '/^(check ZazBefore$/,/^(/s/EzCopy F L B/EzCopy B L F/'
change_conclusion ZazBegin '/^(check ZazBegin$/,/^(/s/ZazReady L D log A D/ZazFull L log A D/'
change_conclusion ZazAppend '/^(check ZazAppend$/,/^(/s/ZazFull L log V G/ZazFull L log V B/'
change_conclusion ZazAppend '/^(check ZazAppend$/,/^(/s/ErStore k x y l f (B h)/ErStore k x y l f (D h)/'
change_conclusion ZazStep '/^(check ZazStep$/,/^(/s/McWordEq (D h) McZero/McWordEq (B h) McZero/'
change_conclusion ZazStep '/^(check ZazStep$/,/^(/s/ZazFull L log U E/ZazFull L log S E/'
change_conclusion ZazNode '/^(check ZazNode$/,/^(/s/(view H) (FbAt ptr H)/(view H) (FbAt ptr F)/'
change_conclusion ZazNode '/^(check ZazNode$/,/^(/s/(view F) (FbAt ptr F)/(view H) (FbAt ptr F)/'
change_conclusion ZazDifferent '/^(check ZazDifferent$/,/^(/s/(BiLt i j)/(BiLe i j)/'
change_conclusion ZazLeaf '/^(check ZazLeaf$/,/^(/s/(BiS (BiS (BiS Pk11)))/(BiS (BiS Pk11))/'
change_conclusion ZazLeaf '/^(check ZazLeaf$/,/^(/s/(ZazAtom j)/(ZazAtom Pk2)/'
change_conclusion ZazFork '/^(check ZazFork$/,/^(/s/(ZazBranch j)/(ZazBranch Pk9)/'
change_conclusion ZazFork '/^(check ZazFork$/,/^(/s/(KzFlat word (word j) s)/(KzFlat word (word j) BiStay)/'
change_conclusion ZazAtomic '/^(check ZazAtomic$/,/^(/s/(McLive (view F) McZero)/(McLive (view F) x)/'
change_conclusion ZazAtomic '/^(check ZazAtomic$/,/^(/s/(Not (McWordEq (word Pk3) (word j)))/(McWordEq (word Pk3) (word j))/'
change_conclusion ZazAtomic '/^(check ZazAtomic$/,/^(/s/slot actual (word j) x McZero/slot actual (word j) x x/'
change_conclusion ZazBinary '/^(check ZazBinary$/,/^(/s/(McLive (view F) y)/(McLive (view F) x)/'
change_conclusion ZazBinary '/^(check ZazBinary$/,/^(/s/(Not (McWordEq (word Pk3) (word j)))/(McWordEq (word Pk3) (word j))/'
change_conclusion ZazBinary '/^(check ZazBinary$/,/^(/s/slot actual (word j) x y/slot actual (word j) y x/'
change_conclusion ZazInitial '/^(check ZazInitial$/,/^(/s/ZazState view P slot ptr L/ZazState view P max ptr L/'
change_conclusion ZazInitial '/^(check ZazInitial$/,/^(/s/idx at L (view origin)/idx at max (view origin)/'
change_conclusion ZazIssue '/^(check ZazIssue$/,/^(/s/(I F) (result F H w)/(I H) (result F H w)/'
change_conclusion ZazIssue '/^(check ZazIssue$/,/^(/s/(result F H w)/(result H F w)/'
change_conclusion ZazRun '/^(check ZazRun$/,/^(/s/(P F) (lo F)/(lo F) (P F)/'
change_conclusion ZazRun '/^(check ZazRun$/,/^(/s/ZazParse word actual S budget E r t/ZazParse word actual S r E budget t/'
change_conclusion ZazRun '/^(check ZazRun$/,/^(/s/(I S) (result S E t)/(I E) (result S E t)/'
change_conclusion ZazRun '/^(check ZazRun$/,/^(/s/result S E t/result E S t/'
change_conclusion ZazEmit '/^(check ZazEmit$/,/^(/s/(R A m B n v)/(R S m B n v)/'
change_conclusion ZazEmit '/^(check ZazEmit$/,/^(/s/(actual (word i) u v B n E r t)/(actual (word i) u v B m E r t)/'
change_conclusion ZazEmit '/^(check ZazEmit$/,/^(/s/(R F b H c w)/(R F b H c x)/'
change_conclusion ZazCombine '/^(check ZazCombine$/,/^(/s/actual A m B n y/actual A b B n y/'
change_conclusion ZazCombine '/^(check ZazCombine$/,/^(/s/(actual (word j) x y B n H c w)/(actual (word j) y x B n H c w)/'
change_conclusion ZazClear '/^(check ZazClear$/,/^(/s/(BiS (FgThird (idx root)))/(FgThird (idx root))/'
change_conclusion ZazClear '/^(check ZazClear$/,/^(/s/(McWordEq (S slot) McZero)/(McWordEq (S slot) root)/'
change_conclusion ZazClear '/^(check ZazClear$/,/^(/s/(JwFits word idx BiZ)/(JwFits word idx (BiS BiZ))/'
change_conclusion ZazGate '/^(check ZazGate$/,/^(/s/(BiS (FgThird (idx root)))/(FgThird (idx root))/'
change_conclusion ZazGate '/^(check ZazGate$/,/^(/s/(live slot)/(live (idx root))/'
change_conclusion ZazGate '/^(check ZazGate$/,/^(/s/(idx (S slot))/(idx root)/'
change_conclusion ZazObserved '/^(check ZazObserved$/,/^(/s/(BiLt q L)/(BiLe q L)/'
change_conclusion ZazObserved '/^(check ZazObserved$/,/^(/s/at L q i x y/at L i q x y/'
change_conclusion ZazObserved '/^(check ZazObserved$/,/^(/s/(FbAt ptr F) v (view G)/(FbAt ptr F) x (view G)/'
change_conclusion ZazObserved '/^(check ZazObserved$/,/^(/s/(view G) (FbAt ptr G)/(view G) (FbAt ptr F)/'
change_conclusion ZazSlot '/^(check ZazSlot$/,/^(/s/(live slot)/(live L)/'
change_conclusion ZazSlot '/^(check ZazSlot$/,/^(/s/lo slot actual k x y/hi slot actual k x y/'
change_conclusion ZazSlot '/^(check ZazSlot$/,/^(/s/(H slot) (F slot)/(H L) (F slot)/'
change_conclusion ZazSlot '/^(check ZazSlot$/,/^(/s/(H slot) (F slot)/(H slot) (origin slot)/'
change_conclusion ZazEntry '/^(check ZazEntry$/,/^(/s/slot source origin S/slot source origin origin/'
change_conclusion ZazEntry '/^(check ZazEntry$/,/^(/s/KzSeen view S root/KzSeen view origin root/'
change_conclusion ZazEntry '/^(check ZazEntry$/,/^(/s/(S slot) McZero/(S L) McZero/'
change_conclusion ZazEntry '/^(check ZazEntry$/,/^(/s/(view S) (FbAt ptr S)/(view S) (FbAt ptr origin)/'
change_conclusion ZazRecursive '/^(check ZazRecursive$/,/^(/s/(mem (KDen M x0 env) (KDen M t0 env))/(mem (KDen M t0 env) (KDen M x0 env))/'
change_conclusion ZazRecursive '/^(check ZazRecursive$/,/^(/s/(mark root depth S budget E r w)/(mark root depth S r E budget w)/'
change_conclusion ZazRecursive '/^(check ZazRecursive$/,/^(/s/ZazParse word actual origin before S budget root/ZazParse word actual origin before S r root/'
change_conclusion ZazRecursive '/^(check ZazRecursive$/,/^(/s/ZazParse word actual origin before S budget root/ZazParse word actual origin before E budget root/'
change_conclusion ZbaTraverse '/^(check ZbaTraverse$/,/^(/s/(And (P E)/(And (P S)/'
change_conclusion ZbaTraverse '/^(check ZbaTraverse$/,/^(/s/McLive (view E) t/McLive (view S) t/'
change_conclusion ZbaTraverse '/^(check ZbaTraverse$/,/^(/s/McRow (view E) t/McRow (view E) McZero/'
change_conclusion ZbaTraverse '/^(check ZbaTraverse$/,/^(/s/McPrefix (view S) (view E)/McPrefix (view E) (view S)/'
change_conclusion ZbaTelescopeStep '/^(check ZbaTelescopeStep$/,/^(/s/(ZayAt view lo P infer BiZ)/(ZayAt view lo P infer (BiS BiZ))/'
change_conclusion ZbaTelescopeStep '/^(check ZbaTelescopeStep$/,/^(/s/infer head F b H c t/infer head F c H b t/'
change_conclusion ZbaTelescopeStep '/^(check ZbaTelescopeStep$/,/^(/s/(KzSeen view H t)/(KzSeen view F t)/'
change_conclusion ZbaTelescopeStep '/^(check ZbaTelescopeStep$/,/^(/s/McPrefix (view F) (view H)/McPrefix (view H) (view F)/'
change_conclusion ZbaSequenceNil '/^(check ZbaSequenceNil$/,/^(/s/origin before BiZ rules/origin BiZ BiZ rules/'
change_conclusion ZbaSequenceExtend '/^(check ZbaSequenceExtend$/,/^(/s/step F b G m (rules j)/step F b G m (rules (BiS j))/'
change_conclusion ZbaSequenceExtend '/^(check ZbaSequenceExtend$/,/^(/s/before G m (BiS j)/before G b (BiS j)/'
change_conclusion ZbaSequenceRun '/^(check ZbaSequenceRun$/,/^(/s/(BiLt j n)/(BiLe j n)/'
change_conclusion ZbaSequenceRun '/^(check ZbaSequenceRun$/,/^(/s/KzSeen view H (rules j)/KzSeen view origin (rules j)/'
change_conclusion ZbaSequenceRun '/^(check ZbaSequenceRun$/,/^(/s/McPrefix (view origin) (view H)/McPrefix (view H) (view origin)/'
change_conclusion ZbaLookup '/^(check ZbaLookup$/,/^(/s/(Not (BiEq j BiZ))/(BiEq j BiZ)/'
change_conclusion ZbaLookup '/^(check ZbaLookup$/,/^(/s/(BiLe j n)/(BiLe j (BiS n))/'
change_conclusion ZbaLookup '/^(check ZbaLookup$/,/^(/s/(BiEq (BiS i) j)/(BiEq i j)/'
change_conclusion ZbaCount '/^(check ZbaCount$/,/^(/s/(BiNat n)/(BiNat c)/'
change_conclusion ZbaStartup '/^(check ZbaStartup$/,/^(/s/(BiLt j n)/(BiLe j n)/'
change_conclusion ZbaStartup '/^(check ZbaStartup$/,/^(/s/ZazParse word actual F b S m t/ZazParse word actual F before S m t/'
change_conclusion ZbaStartup '/^(check ZbaStartup$/,/^(/s/KzSeen view S t/KzSeen view F t/'
change_conclusion ZbaFirst '/^(check ZbaFirst$/,/^(/s/(BiEq (BiS i) j)/(BiEq i j)/'
change_conclusion ZbaFirst '/^(check ZbaFirst$/,/^(/s/(ZazParse word actual F b S m t)/(ZazParse word actual F m S b t)/'
change_conclusion ZbaFirst '/^(check ZbaFirst$/,/^(/s/(ZabTrace quote (view S) (idx (S slot)))/(ZabTrace quote (view S) (idx (F slot)))/'
change_conclusion ZbaFirst '/^(check ZbaFirst$/,/^(/s/(KzSeen view S (rules i))/(KzSeen view F (rules i))/'
change_conclusion ZauBefore '/^(check ZauBefore$/,/^(/s/(McPrefix X Y)/(McPrefix Y X)/'
change_conclusion ZauBefore '/^(check ZauBefore$/,/^(/s/(McPrefix X Y)/(McExtend X Y)/'
change_conclusion ZauBody '/^(check ZauBody$/,/^(/s/(McPrefix (view S) (view F))/(McPrefix (view F) (view S))/'
change_conclusion ZauBody '/^(check ZauBody$/,/^(/s/(McPrefix (view S) (view F))/(McPrefix (view N) (view F))/'
change_conclusion ZauFinish '/^(check ZauFinish$/,/^(/s/(McPrefix (view S) (view E))/(McPrefix (view E) (view S))/'
change_conclusion ZauFinish '/^(check ZauFinish$/,/^(/s/(McSyntax (McRow (view H) root))/(McSyntax (McRow (view H) v))/'
change_conclusion ZauStep '/^(check ZauStep$/,/^(/s/(ZauAt view lo mark infer (BiS depth))/(ZauAt view lo mark infer depth)/'
change_conclusion ZauStep '/^(check ZauStep$/,/^(/s/(arm root depth k x y S mid E r w)/(arm root depth k x y S budget E r w)/'
change_conclusion ZauStep '/^(check ZauStep$/,/^(/s/(McPrefix (view S) (view E))/(McPrefix (view E) (view S))/'
change_conclusion ZauGrow '/^(check ZauGrow$/,/^(/s/(mark t depth S b E r w)/(mark t depth S b E r t)/'
change_conclusion ZauGrow '/^(check ZauGrow$/,/^(/s/(infer t depth S b E r w)/(infer t (BiS depth) S b E r w)/'
change_conclusion ZauGrow '/^(check ZauGrow$/,/^(/s/(McPrefix (view S) (view E))/(McPrefix (view E) (view S))/'
change_conclusion ZauLambda '/^(check ZauLambda$/,/^(/s/(McPrefix (view S) (view E))/(McPrefix (view E) (view S))/'
change_conclusion ZauLambda '/^(check ZauLambda$/,/^(/s/(KzSeen view H root)/(KzSeen view F root)/'
change_conclusion ZauLambda '/^(check ZauLambda$/,/^(/s/(And (BiNat (BiS depth)) (mark z/(And (BiNat depth) (mark z/'
change_conclusion ZauSave '/^(check ZauSave$/,/^(/s/(McLive (view E) x)/(McLive (view E) w)/'
change_conclusion ZauSave '/^(check ZauSave$/,/^(/s/(McRow (view H) x)/(McRow (view H) t)/'
change_conclusion ZauLeaf '/^(check ZauLeaf$/,/^(/s/(KzSeen view S y)/(KzSeen view S x)/'
change_conclusion ZauLeaf '/^(check ZauLeaf$/,/^(/s/(McRow (view E) u)/(McRow (view E) w)/'
change_conclusion ZauSort '/^(check ZauSort$/,/^(/s/(McLive (view E) y)/(McLive (view E) x)/'
change_conclusion ZauSort '/^(check ZauSort$/,/^(/s/(McRow (view S) y)/(McRow (view S) root)/'
change_conclusion ZauBinder '/^(check ZauBinder$/,/^(/s/(McPrefix (view S) (view E))/(McPrefix (view E) (view S))/'
change_conclusion ZauBinder '/^(check ZauBinder$/,/^(/s/(mark x d S mid A j ty)/(mark x depth S mid A j ty)/'
change_conclusion ZauBinder '/^(check ZauBinder$/,/^(/s/(mark z d N n F b t)/(mark z d C m F b t)/'
change_conclusion ZauBinder '/^(check ZauBinder$/,/^(/s/(KzSeen view H root)/(KzSeen view H v)/'
change_conclusion ZatRecursive '/^(check ZatRecursive$/,/^(/s/(mark root depth S budget E r w)/(mark root depth S r E budget w)/'
change_conclusion ZatRecursive '/^(check ZatRecursive$/,/^(/s/(ZatFields view lo tree word idx addr len max pick slot source head mark/(ZatFields view lo tree word idx addr len max pick slot source head hot/'
change_conclusion ZatGuard '/^(check ZatGuard$/,/^(/s/(node k x y F b H c w)/(node k y x F b H c w)/'
change_conclusion ZatGuard '/^(check ZatGuard$/,/^(/s/(McLive (view H) w)/(McLive (view F) w)/'
change_conclusion ZatGuard '/^(check ZatGuard$/,/^(/s/(McSyntax (McRow (view H) w))/(McSyntax (McRow (view H) x))/'
change_conclusion ZatLambda '/^(check ZatLambda$/,/^(/s/(lo A) (lo F) (KzSeen view S x)/(lo B) (lo F) (KzSeen view S x)/'
change_conclusion ZatLambda '/^(check ZatLambda$/,/^(/s/(KzSeen view H root) (KzSeen view H v)/(KzSeen view H root) (KzSeen view F v)/'
change_conclusion ZatLambda '/^(check ZatLambda$/,/^(/s/(tree F t) (tree H v)/(tree F t) (tree H t)/'
change_conclusion ZatPermit '/^(check ZatPermit$/,/^(/s/(McLive (view G) v)/(McLive (view F) v)/'
change_conclusion ZatPermit '/^(check ZatPermit$/,/^(/s/(McSyntax (McRow (view G) v))/(McSyntax (McRow (view G) x))/'
change_conclusion ZatLift '/^(check ZatLift$/,/^(/s/(McLive (view H) w)/(McLive (view H) y)/'
change_conclusion ZatLift '/^(check ZatLift$/,/^(/s/(McSyntax (McRow (view H) w))/(McSyntax (McRow (view F) w))/'
change_conclusion ZatRaise '/^(check ZatRaise$/,/^(/s/(KzSeen view H v)/(KzSeen view H w)/'
change_conclusion ZatRaise '/^(check ZatRaise$/,/^(/s/(ZakPrep (view S) (view H))/(ZakPrep (view H) (view S))/'
change_conclusion ZatRaise '/^(check ZatRaise$/,/^(/s/(UvSucc (levels x))/(levels x)/'
change_conclusion ZasRecursive '/^(check ZasRecursive$/,/^(/s/(mark root depth S budget E r w)/(mark root depth S r E budget w)/'
change_conclusion ZasRecursive '/^(check ZasRecursive$/,/^(/s/(ZarData p atoms table view lo tree head hot/(ZarData p atoms table view lo tree head mark/'
change_conclusion ZasRecursive '/^(check ZasRecursive$/,/^(/s/(ZasFields view lo tree word idx addr len max pick slot source head mark/(ZasFields view lo tree word idx addr len max pick slot source head hot/'
change_conclusion ZasFresh '/^(check ZasFresh$/,/^(/s/(And (lo C)/(And (lo B)/'
change_conclusion ZasFresh '/^(check ZasFresh$/,/^(/s/(put McI u v)/(put McW u v)/'
change_conclusion ZasFresh '/^(check ZasFresh$/,/^(/s/(P (view C))/(P (view B))/'
change_conclusion ZasFresh '/^(check ZasFresh$/,/^(/s/(view V) McNone)/(view V) (McOne McI x y))/'
change_conclusion ZasLambda '/^(check ZasLambda$/,/^(/s/(site ty A j B l level)/(site ty A j C l level)/'
change_conclusion ZasLambda '/^(check ZasLambda$/,/^(/s/(word Pk3) x B l C m a/(word Pk3) y B l C m a/'
change_conclusion ZasLambda '/^(check ZasLambda$/,/^(/s/(tree A ty)/(tree B ty)/'
change_conclusion ZasEdit '/^(check ZasEdit$/,/^(/s/(McLive U y)/(McLive U x)/'
change_conclusion ZasBlank '/^(check ZasBlank$/,/^(/s/McPointer McHeadAt U x y/McPointer McTypeAt U x y/'
change_conclusion ZasType '/^(check ZasType$/,/^(/s/(McLive U y)/(McLive S y)/'
change_conclusion ZasHead '/^(check ZasHead$/,/^(/s/(McLive U y)/(McLive U v)/'
change_conclusion ZasBoot '/^(check ZasBoot$/,/^(/s/McLive (view origin) y/McLive (view origin) x/'
change_conclusion ZasReach '/^(check ZasReach$/,/^(/s/McPointer McHeadAt (view H) x y/McPointer McTypeAt (view H) x y/'
change_conclusion ZasReach '/^(check ZasReach$/,/^(/s/McLive (view H) y/McLive (view origin) y/'
change_conclusion ZasCarry '/^(check ZasCarry$/,/^(/s/McLive (view L) t/McLive (view L) McZero/'
change_conclusion ZasCarry '/^(check ZasCarry$/,/^(/s/McRow (view L) t/McRow (view L) McZero/'
change_conclusion ZasJoin '/^(check ZasJoin$/,/^(/s/ZakPrep (view H) (view G)/ZakPrep (view G) (view H)/'
change_conclusion ZasJoin '/^(check ZasJoin$/,/^(/s/(view H) (view G)))) (And (lo G)/(view H) (view G)))) (And (lo H)/'
change_conclusion ZasResume '/^(check ZasResume$/,/^(/s/FxFive (idx t)) (len L)/FxFive (idx t)) (len H)/'
change_conclusion ZasResume '/^(check ZasResume$/,/^(/s/CxPut pick L (addr L (FxFive (idx t))) w/CxPut pick L (addr L (FsSix (idx t))) w/'
change_conclusion ZasDomain '/^(check ZasDomain$/,/^(/s/ZakPrep (view A) (view C)/ZakPrep (view C) (view A)/'
change_conclusion ZasDomain '/^(check ZasDomain$/,/^(/s/(word Pk3) x B l C m a/(word Pk3) x A l C m a/'
change_conclusion ZasHit '/^(check ZasHit$/,/^(/s/FxFive (idx t)/FsSix (idx t)/'
change_conclusion ZasHit '/^(check ZasHit$/,/^(/s/CxExit G n v S mid memo/CxExit G n v S mid t/'
change_conclusion ZasSort '/^(check ZasSort$/,/^(/s/(And (lo G)/(And (lo S)/'
change_conclusion ZasSort '/^(check ZasSort$/,/^(/s/(ZakPrep (view S) (view G))/(ZakPrep (view G) (view S))/'
change_conclusion ZasSort '/^(check ZasSort$/,/^(/s/(KzSeen view S t) (mark t/(KzSeen view G t) (mark t/'
change_conclusion ZasSort '/^(check ZasSort$/,/^(/s/(ZadSort word idx addr len max head ty A j B l level)/(ZadSort word idx addr len max head ty B j A l level)/'
change_conclusion ZasSort '/^(check ZasSort$/,/^(/s/(mark ty BiZ A j B l u)/(mark u BiZ A j B l ty)/'
change_conclusion ZasSort '/^(check ZasSort$/,/^(/s/(lo A) (KzSeen view A ty)/(hs A) (KzSeen view A ty)/'
change_conclusion ZasSort '/^(check ZasSort$/,/^(/s/(And (lo B)/(And (hs B)/'
change_conclusion ZasSort '/^(check ZasSort$/,/^(/s/(McEdit X Y put)/(McEdit Y X put)/'
change_conclusion ZasSort '/^(check ZasSort$/,/^(/s/(put McI x y)/(put McW x y)/'
change_conclusion ZasSort '/^(check ZasSort$/,/^(/s/(McWordEq y McZero)/(McWordEq x McZero)/'
change_conclusion ZasEditWrite '/^(check ZasEditWrite$/,/^(/s/let put (McOne McW t v)/let put (McOne McI t v)/'
change_conclusion ZasEditWrite '/^(check ZasEditWrite$/,/^(/s/let i (BiS (BiS (FgThird (idx t))))/let i (BiS (FgThird (idx t)))/'
change_conclusion ZasBound '/^(check ZasBound$/,/^(/s/(addr H (FxFive (idx t))) v) b v/(addr H (FxFive (idx t))) v) b w/'
change_conclusion ZasBound '/^(check ZasBound$/,/^(/s/(P (view G))/(P (view H))/'
change_conclusion ZasStore '/^(check ZasStore$/,/^(/s/(McLive (view G) w)/(McLive (view H) w)/'
change_conclusion ZasStore '/^(check ZasStore$/,/^(/s/(put McI x y)/(put McW x y)/'
change_conclusion ZarRecursive '/^(check ZarRecursive$/,/^(/s/(mark root depth S budget E r w)/(mark root depth S r E budget w)/'
change_conclusion ZarRecursive '/^(check ZarRecursive$/,/^(/s/(ZarData p atoms table view lo tree head hot/(ZarData p atoms table view lo tree head mark/'
change_conclusion ZarSave '/^(check ZarSave$/,/^(/s/(ZarHold view lo)/(ZaoQuiet view lo)/'
change_conclusion ZarSave '/^(check ZarSave$/,/^(/s/idx addr len max pick/idx addr len BiZ pick/'
change_conclusion ZarDispatch '/^(check ZarDispatch$/,/^(/s/(ZarHold view lo)/(ZaoQuiet view lo)/'
change_conclusion ZarDispatch '/^(check ZarDispatch$/,/^(/s/(ZaqData view lo tree word idx addr len max pick slot node head mark/(ZaqData view lo tree word idx addr len max pick slot node mark head/'
change_conclusion ZarApart '/^(check ZarApart$/,/^(/s/BiNe slot (places (scan F L) i)/BiNe slot (places (scan F L) L)/'
change_conclusion ZarApart '/^(check ZarApart$/,/^(/s/BiNe (ptr j) (places (scan F L) i)/BiNe (ptr i) (places (scan F L) i)/'
change_conclusion ZarBinder '/^(check ZarBinder$/,/^(/s/mark (ZarHold view lo) site/mark (ZaoQuiet view lo) site/'
change_conclusion ZarBinder '/^(check ZarBinder$/,/^(/s/mark (ZarHold view lo) site p atoms table levels root depth S mid E r w/mark (ZarHold view lo) site p atoms table levels root depth E mid S r w/'
change_conclusion ZarLambda '/^(check ZarLambda$/,/^(/s/mark (ZarHold view lo) site/mark (ZaoQuiet view lo) site/'
change_conclusion ZarLambda '/^(check ZarLambda$/,/^(/s/mark (ZarHold view lo) site p atoms table levels root depth S mid E r w/mark (ZarHold view lo) site p atoms table levels root depth S mid E r root/'
change_conclusion ZarPermit '/^(check ZarPermit$/,/^(/s/(target k x y F b G n v)/(bare k x y F b G n v)/'
change_conclusion ZarPermit '/^(check ZarPermit$/,/^(/s/(McEdit (view F) (view G) McNone)/(McEdit (view G) (view F) McNone)/'
change_conclusion ZarStart '/^(check ZarStart$/,/^(/s/(ZarTrail view lo A A)/(ZarTrail view lo A (fn i BiI McZero))/'
change_conclusion ZarJoin '/^(check ZarJoin$/,/^(/s/(ZarTrail view lo B C)/(ZarTrail view lo C B)/'
change_conclusion ZarJoin '/^(check ZarJoin$/,/^(/s/(ZarTrail view lo A C)/(ZarTrail view lo C A)/'
change_conclusion ZarStep '/^(check ZarStep$/,/^(/s/(node k x y F b H c w)/(actual k x y F b H c w)/'
change_conclusion ZarStep '/^(check ZarStep$/,/^(/s/(ZarTrail view lo F H)/(ZarTrail view lo H F)/'
change_conclusion ZarSilence '/^(check ZarSilence$/,/^(/s/(ZarTrail view lo A B) (ZaoQuiet view lo A B)/(ZarTrail view lo A B) (ZaoQuiet view lo B A)/'
change_conclusion ZarPrep '/^(check ZarPrep$/,/^(/s/(ZakPrep (view A) (view B))/(ZakPrep (view B) (view A))/'
change_conclusion ZarMove '/^(check ZarMove$/,/^(/s/(lo A) (And (lo B)/(lo B) (And (lo A)/'
change_conclusion ZarMove '/^(check ZarMove$/,/^(/s/(And (lo B) (ZaoQuiet view lo A B))/(And (lo B) (ZaoQuiet view lo B A))/'
change_conclusion ZarFrame '/^(check ZarFrame$/,/^(/s/(FbAt (addr F) F)/(FbAt ptr F)/'
change_conclusion ZarFrame '/^(check ZarFrame$/,/^(/s/Rw7 (view F)/Rw6 (view F)/'
change_conclusion ZarFresh '/^(check ZarFresh$/,/^(/s/(And (lo C)/(And (lo B)/'
change_conclusion ZarFresh '/^(check ZarFresh$/,/^(/s/ZaoQuiet view lo B C/ZaoQuiet view lo C B/'
change_conclusion ZarHit '/^(check ZarHit$/,/^(/s/McSet S S McHeadAt/McSet S S McTypeAt/'
change_conclusion ZarGuard '/^(check ZarGuard$/,/^(/s/(McEdit (view F) (view H) McNone)/(McEdit (view H) (view F) McNone)/'
change_conclusion ZarGuard '/^(check ZarGuard$/,/^(/s/(node k x y F b H c w)/(node k x y F c H b w)/'
change_conclusion ZarHead '/^(check ZarHead$/,/^(/s/(replace y x BiZ BiZ HmHeadLimit S mid H j z)/(replace y y BiZ BiZ HmHeadLimit S mid H j z)/'
change_conclusion ZarHead '/^(check ZarHead$/,/^(/s/(replace Y y BiZ BiZ HmHeadLimit F a H j z)/(replace Y y BiZ BiZ HmHeadLimit S mid H j z)/'
change_conclusion ZarHead '/^(check ZarHead$/,/^(/s/(ZaoQuiet view lo F H)/(ZaoQuiet view lo H F)/'
change_conclusion ZarLift '/^(check ZarLift$/,/^(/s/(McEdit (view F) (view H) McNone)/(McEdit (view H) (view F) McNone)/'
change_conclusion ZarLift '/^(check ZarLift$/,/^(/s/(source k x y F b H c w)/(actual k x y F b H c w)/'
change_conclusion ZarReads '/^(check ZarReads$/,/^(/s/(And (hs B) (ZapPath view hs head S active B))/(And (hs A) (ZapPath view hs head S active B))/'
change_conclusion ZarReads '/^(check ZarReads$/,/^(/s/(ZaiSort D p atoms table (tree A t) (levels level))/(ZaiSort D p atoms table (tree A t) (levels t))/'
change_conclusion ZarSkip '/^(check ZarSkip$/,/^(/s/(And (lo E) (ZapPath view lo head origin hot E))/(And (lo S) (ZapPath view lo head origin hot E))/'
change_conclusion ZarSkip '/^(check ZarSkip$/,/^(/s/(ZapPath view lo head origin hot E)/(ZapPath view lo head S hot E)/'
change_conclusion ZarRoot '/^(check ZarRoot$/,/^(/s/(And (lo S) (ZapPath view lo head S hot S))/(And (lo E) (ZapPath view lo head S hot S))/'
change_conclusion ZarRoot '/^(check ZarRoot$/,/^(/s/(ZapPath view lo head S hot S)/(ZapPath view lo head E hot S)/'
change_conclusion ZarSafe '/^(check ZarSafe$/,/^(/s/(lo S)/(lo origin)/'
change_conclusion ZarSafe '/^(check ZarSafe$/,/^(/s/(head t d H b E n v)/(head t d E b H n v)/'
change_conclusion ZarSlot '/^(check ZarSlot$/,/^(/s/(CxPut pick F slot (word (BiS (idx (F slot)))))/(CxPut pick F slot (word (idx (F slot))))/'
change_conclusion ZarSlot '/^(check ZarSlot$/,/^(/s/(BiLe (BiS (idx (F slot))) max)/(BiLe (idx (F slot)) max)/'
change_conclusion ZarExtend '/^(check ZarExtend$/,/^(/s/(node k x y)/(node k y x)/'
change_conclusion ZarReplace '/^(check ZarReplace$/,/^(/s/(ZarTrail view lo F H)/(ZarTrail view lo H F)/'
change_conclusion ZarOpen '/^(check ZarOpen$/,/^(/s/(ZarTrail view lo F H)/(ZarTrail view lo F F)/'
change_conclusion ZarClose '/^(check ZarClose$/,/^(/s/(ZarTrail view lo F H)/(ZarTrail view lo H H)/'
change_conclusion ZarAfter '/^(check ZarAfter$/,/^(/s/(ZarReady lo node)/(ZarReady lo actual)/'
change_conclusion ZarLocal '/^(check ZarLocal$/,/^(/s/(lo C)/(lo B)/'
change_conclusion ZarChoice '/^(check ZarChoice$/,/^(/s/(And (lo H) (ZarTrail view lo G H))/(And (lo G) (ZarTrail view lo G H))/'
change_conclusion ZarChoice '/^(check ZarChoice$/,/^(/s/(ZarTrail view lo G H)/(ZarTrail view lo H G)/'
change_conclusion ZarWalk '/^(check ZarWalk$/,/^(/s/(rec y a (s i) close g U r V m v)/(rec y a i close g U r V m v)/'
change_conclusion ZarOpening '/^(check ZarOpening$/,/^(/s/(RzStep word idx addr len node) t a i close fuel F b H c w/(RzStep word idx addr len node) t a i close fuel H b F c w/'
change_conclusion ZarClosing '/^(check ZarClosing$/,/^(/s/(LxStep word idx addr len node) t a i close fuel F b H c w/(LxStep word idx addr len node) t a i close fuel F c H b w/'
change_conclusion ZarTail '/^(check ZarTail$/,/^(/s/(node (word Pk8) x z G n H c w)/(node (word Pk8) x z F n H c w)/'
change_conclusion ZaqIndex '/^(check ZaqIndex$/,/^(/s/(head x d A a B b y)/(head x d A b B a y)/'
change_conclusion ZaqIndex '/^(check ZaqIndex$/,/^(/s/(good (tree A x) (tree B y))/(good (tree B y) (tree A x))/'
change_conclusion ZaqLocal '/^(check ZaqLocal$/,/^(/s/(hist S) (hist E)/(hist S) (hist S)/'
change_conclusion ZaqLocal '/^(check ZaqLocal$/,/^(/s/max (idx root) y/max (idx root) x/'
change_conclusion ZaqParse '/^(check ZaqParse$/,/^(/s/McHeadAt X x/McTypeAt X x/'
change_conclusion ZaqParse '/^(check ZaqParse$/,/^(/s/(readable (view S)) (readable (view origin))/(readable (view origin)) (readable (view S))/'
change_conclusion ZaqRaise '/^(check ZaqRaise$/,/^(/s/(word (BiS (idx x)))/(word (idx x))/'
change_conclusion ZaqRaise '/^(check ZaqRaise$/,/^(/s/(hist S) (hist E)/(hist S) (hist S)/'
change_conclusion ZaqReads '/^(check ZaqReads$/,/^(/s/(tree A t) (levels level)/(tree B t) (levels level)/'
change_conclusion ZaqReads '/^(check ZaqReads$/,/^(/s/ZapPath view hs head S active B/ZapPath view hs head S active A/'
change_conclusion ZaqSort '/^(check ZaqSort$/,/^(/s/(tree A t) (levels level)/(tree B t) (levels level)/'
change_conclusion ZaqSort '/^(check ZaqSort$/,/^(/s/ZapPath view hs head origin active B/ZapPath view hs head origin active A/'
change_conclusion ZaqStep '/^(check ZaqStep$/,/^(/s/(hist S) (hist E)/(hist E) (hist S)/'
change_conclusion ZaqStep '/^(check ZaqStep$/,/^(/s/(mark root depth S budget E r w)/(mark root depth S r E budget w)/'
change_conclusion ZaqStore '/^(check ZaqStore$/,/^(/s/(put McW x y)/(put McI x y)/'
change_conclusion ZaqStore '/^(check ZaqStore$/,/^(/s/(P E)/(P H)/'
change_conclusion ZaqQuiet '/^(check ZaqQuiet$/,/^(/s/ZapPath view hs head origin active/ZapPath view hs active origin head/'
change_conclusion ZaqQuiet '/^(check ZaqQuiet$/,/^(/s/ZapPath view hs head origin active/ZapPath view hs head origin head/'
change_conclusion ZaqPromote '/^(check ZaqPromote$/,/^(/s/(And (BiNat (BiS d))/(And (BiNat d)/'
change_conclusion ZaqPromote '/^(check ZaqPromote$/,/^(/s/(And (mark t (BiS d) S b E n w) (hist S))/(And (mark t (BiS d) S b E n w) (hist E))/'
change_conclusion ZaqEnter '/^(check ZaqEnter$/,/^(/s/BqQuote p atoms g (tree A ty) u/BqQuote p atoms g (tree B ty) u/'
change_conclusion ZaqEnter '/^(check ZaqEnter$/,/^(/s/(hist N) P/(hist C) P/'
change_conclusion ZafAcross '/^(check ZafAcross$/,/^(/s/(MzUnder D A v x ty)/(MzUnder D A v ty x)/'
change_conclusion ZafChild '/^(check ZafChild$/,/^(/s/(test (tree N root) (tree F w))/(test (tree F w) (tree N root))/'
change_conclusion ZafReturn '/^(check ZafReturn$/,/^(/s/(ZafClosed (tree F w))/(ZafClosed (tree N w))/'
change_conclusion ZafMiss '/^(check ZafMiss$/,/^(/s/(BiS (BiS (idx root)))/(BiS (idx root))/'
change_conclusion ZafViews '/^(check ZafViews$/,/^(/s/(MlAbstract (MzUnder D A) MlGraphClose (d (view Y) w) v x)/(MlAbstract (MzUnder D A) MlGraphClose (d (view G) w) v x)/'
change_conclusion ZjMaxRead '/^(check ZjMaxRead$/,/^(/s/(CxOk (cont v) H b ok)/(CxOk (cont v) H (BiS b) ok)/'
change_conclusion ZjMaxRead '/^(check ZjMaxRead$/,/^(/s/(McWordEq v r)/(McWordEq v (H (D j)))/'
change_conclusion ZjLowerRun '/^(check ZjLowerRun$/,/^(/s/CxSub max (idx r) (BiS BiZ)/CxSub max (idx r) BiZ/'
change_conclusion ZjChoose '/^(check ZjChoose$/,/^(/s/(CxIf D binary leaf)/(CxIf D leaf binary)/'
change_conclusion ZjValues '/^(check ZjValues$/,/^(/s/(ZjGreatest idx v (H (D a)) l)/(ZjGreatest idx v (H (D a)) f)/'
change_conclusion ZjValues '/^(check ZjValues$/,/^(/s/(idx y) Pk4 s/(idx y) Pk3 s/'
change_conclusion ZjPosted '/^(check ZjPosted$/,/^(/s/FwRow k x y l f McZero McZero/FwRow k x y f l McZero McZero/'
change_conclusion ZjPosted '/^(check ZjPosted$/,/^(/s/(H (ptr q))/(H (A q))/'
change_conclusion ZjChecked '/^(check ZjChecked$/,/^(/s/(ZiBuffer D A pick F H a end cap)/(ZiBuffer D A pick H F a end cap)/'
change_conclusion ZjOpens '/^(check ZjOpens$/,/^(/s/(ZhAt q b)/(ZhAt q start)/'
change_conclusion ZjContracts '/^(check ZjContracts$/,/^(/s/(ZiStable safe node slot)/(ZiStable safe node L)/'
change_conclusion ZjSound '/^(check ZjSound$/,/^(/s/(mem (KDen L term env) (KDen L ty env))/(mem (KDen L ty env) (KDen L term env))/'
change_conclusion ZiCopied '/^(check ZiCopied$/,/^(/s/(H (A j))/(H (D j))/'
change_conclusion ZiCopied '/^(check ZiCopied$/,/^(/s/(A i) v/(D i) v/'
change_conclusion ZiGrow '/^(check ZiGrow$/,/^(/s/PdPlus cap cap twice/PdPlus a cap twice/'
change_conclusion ZiGrow '/^(check ZiGrow$/,/^(/s/alloc twice/alloc end/'
change_conclusion ZiGrow '/^(check ZiGrow$/,/^(/s/BiLt i size/BiLt i limit/'
change_conclusion ZiHead '/^(check ZiHead$/,/^(/s/(H (ptr q))/(G (ptr q))/'
change_conclusion ZiLink '/^(check ZiLink$/,/^(/s/Pk7 (BiS (FsSix i))/Pk2 (BiS (FsSix i))/'
change_conclusion ZiLink '/^(check ZiLink$/,/^(/s/(F (data s)) y/(F (data s)) x/'
change_conclusion ZiScan '/^(check ZiScan$/,/^(/s/(P z)/(P p)/'
change_conclusion ZiFound '/^(check ZiFound$/,/^(/s/(ok F b v)/(ok F b p)/'
change_conclusion ZiHit '/^(check ZiHit$/,/^(/s/CxExit F b v/CxExit F b k/'
change_conclusion ZiMissed '/^(check ZiMissed$/,/^(/s/(G slot)/(H slot)/'
change_conclusion ZiProject '/^(check ZiProject$/,/^(/s/(BiEq b fuel)/(BiEq start fuel)/'
change_conclusion ZiProject '/^(check ZiProject$/,/^(/s/(BiEq q rem)/(BiEq b rem)/'
change_conclusion ZiRange '/^(check ZiRange$/,/^(/s/(McTypeAt S t) (r Pk6)/(McTypeAt S t) (r Pk5)/'
change_conclusion ZiLayout '/^(check ZiLayout$/,/^(/s/(FbAt A M) (view G)/(FbAt A G) (view G)/'
change_conclusion ZiInspect '/^(check ZiInspect$/,/^(/s/(BiEq (rows G) (BiS n))/(BiEq (rows G) n)/'
change_conclusion ZiObserved '/^(check ZiObserved$/,/^(/s/(capacity F) limit cutoff/(rows F) limit cutoff/'
change_conclusion ZiPost '/^(check ZiPost$/,/^(/s/(word Pk10)/(word Pk3)/'
change_conclusion ZiHistory '/^(check ZiHistory$/,/^(/s/(McWordEq (h slot) (G slot))/(McWordEq (h slot) McZero)/'
change_conclusion ZiContracts '/^(check ZiContracts$/,/^(/s/(ZiStable safe node slot)/(ZiStable safe node L)/'
change_conclusion ZiSound '/^(check ZiSound$/,/^(/s/(I KNil term ty)/(I KNil ty term)/'
change_conclusion ZhEight '/^(check ZhEight$/,/^(/s/(A a) (r Rw0)/(A b) (r Rw0)/'
change_conclusion ZhEight '/^(check ZhEight$/,/^(/s/(r Rw6)/(r Rw5)/'
change_conclusion ZhEight '/^(check ZhEight$/,/^(/s/(A h) (r Rw7)/(A g) (r Rw7)/'
change_conclusion ZhKeep '/^(check ZhKeep$/,/^(/s/(F slot) (G slot)/(F slot) (G q)/'
change_conclusion ZhPush '/^(check ZhPush$/,/^(/s/(FbAt A H) size/(FbAt A F) size/'
change_conclusion ZhEmpty '/^(check ZhEmpty$/,/^(/s/(McWordEq link McZero)/(McWordEq link x)/'
change_conclusion ZhNode '/^(check ZhNode$/,/^(/s/(BiEq q rem)/(BiEq n rem)/'
change_conclusion ZhNode '/^(check ZhNode$/,/^(/s/(F slot) (G slot)/(F slot) (G q)/'
change_conclusion ZhNode '/^(check ZhNode$/,/^(/s/(CxExit G b z)/(CxExit G start z)/'
change_conclusion ZhNode '/^(check ZhNode$/,/^(/s/(FbAt ptr G)/(FbAt ptr M)/'
change_conclusion ZhNode '/^(check ZhNode$/,/^(/s/(ErStore k x y l f link)/(ErStore k y x l f link)/'
change_conclusion ZgWalk '/^(check ZgWalk$/,/^(/s/ExScan buf idx k x y p z/ExScan buf idx k x y z p/'
change_conclusion ZgWalk '/^(check ZgWalk$/,/^(/s/ZgEnd buf idx k x y p/ZgEnd buf idx k x y McZero/'
change_conclusion ZgMatch '/^(check ZgMatch$/,/^(/s/(ok h b p)/(ok h b x)/'
change_conclusion ZgInsert '/^(check ZgInsert$/,/^(/s/(r Ic4)/(r Rw5)/'
change_conclusion ZgInsert '/^(check ZgInsert$/,/^(/s/(r Rw7)/(r Rw6)/'
change_conclusion ZgInsert '/^(check ZgInsert$/,/^(/s/(writes H actual)/(writes F actual)/'
change_conclusion ZgReserved '/^(check ZgReserved$/,/^(/s/(Q H actual)/(Q H cap)/'
change_conclusion ZgReserved '/^(check ZgReserved$/,/^(/s/IlRealloc F a cap T/IlRealloc F end cap T/'
change_conclusion ZgPushed '/^(check ZgPushed$/,/^(/s/CxGet ptr L q push/CxGet ptr L n push/'
change_conclusion ZgDecision '/^(check ZgDecision$/,/^(/s/(Not (scan t))/(Not (scan p))/'
change_conclusion ZgDecision '/^(check ZgDecision$/,/^(/s/(BiLt a cutoff)/(BiLt a limit)/'
change_conclusion ZgProjection '/^(check ZgProjection$/,/^(/s/(CxExit G m v)/(CxExit F m v)/'
change_conclusion ZgExec '/^(check ZgExec$/,/^(/s/(BiEq (BiS c) b)/(BiEq c b)/'
change_conclusion ZgExec '/^(check ZgExec$/,/^(/s/(view G) (FbAt ptr G)/(view h) (FbAt ptr G)/'
change_conclusion ZfRead '/^(check ZfRead$/,/^(check ZfNode$/s/(FsSix (idx t))/(FxFive (idx t))/'
change_conclusion ZfNode '/^(check ZfNode$/,/^(check ZfRequest$/s/(McRow U v)/(McRow S v)/'
change_conclusion ZfSix '/^(check ZfSix$/,/^(check ZfReset$/s/(McOne McI t v McI)/(McOne McW t v McI)/'
change_conclusion ZfHistory '/^(check ZfHistory$/,/^(check ZfOldRow$/s/(McRow (view H) v)/(McRow (view H) t)/'
change_conclusion ZfSound '/^(check ZfSound$/,$s/(BiNe (ptr j) (addr F i))/(BiNe slot (addr F i))/'
change_conclusion ZfSound '/^(check ZfSound$/,$s/(McSyntax (key (word i) x y McZero))/(McSyntax (key (word i) y x McZero))/'
change_conclusion ZfSound '/^(check ZfSound$/,$s/(CpTail pick idx (addr F) (len F) max (idx x) v)/(CpTail pick idx (addr F) (len F) max (idx v) x)/'
change_conclusion ZfSound '/^(check ZfSound$/,$s/(I KNil term ty)/(I KNil ty term)/'
change_conclusion ZfLift '/^(check ZfLift$/,/^(check ZfKeys$/s/(RwEqual (McRow U a) k)/(RwEqual (McRow S a) k)/'
change_conclusion ZfSound '/^(check ZfSound$/,$s/(addr F (FsSix (idx x)))/(addr F (FxFive (idx x)))/'
change_conclusion ZeCases '/^(check ZeCases$/,/^(check ZeKeys$/s/(P (word Pk11))/(P (word Pk10))/'
change_conclusion ZeGate '/^(check ZeGate$/,/^(check ZeNode$/s/(F (BiS (BiS j))) y/(F (BiS j)) y/'
change_conclusion ZeNode '/^(check ZeNode$/,/^(check ZeTree$/s/(McDecode d U)/(McDecode d S)/'
change_conclusion ZeAlloc '/^(check ZeAlloc$/,/^(check ZeSound$/s/(tree h x) (tree h y)/(tree h y) (tree h x)/'
change_conclusion ZeSound '/^(check ZeSound$/,$s/(word (idx v)) v/(word (idx v)) McZero/'
change_conclusion ZeSound '/^(check ZeSound$/,$s/(node k x y h b H c t)/(node k y x h b H c t)/'
change_conclusion ZeSound '/^(check ZeSound$/,$s/(I KNil term ty)/(I KNil ty term)/'
change_conclusion ZdStep '/^(check ZdStep$/,/^(check ZdBuilt$/s/(F (BiS n) (DzLift d))/(F n (DzLift d))/'
change_conclusion ZdPeel '/^(check ZdPeel$/,/^(check ZdPad$/s/(McView e S (McRow S t))/(McView d S (McRow S t))/'
change_conclusion ZdWeaken '/^(check ZdWeaken$/,/^(check ZdSeed$/s/(BiLe i j)/(BiLe j i)/'
change_conclusion ZdBound '/^(check ZdBound$/,/^(check ZdUniform$/s/(P (BiS max))/(P max)/'
change_conclusion ZdFamily '/^(check ZdFamily$/,/^(check ZdPost$/s/(McRow (view H) t)/(McRow (view H) McZero)/'
change_conclusion ZdSound '/^(check ZdSound$/,$s/(McDecode d (view H))/(McDecode d (view E))/'
change_conclusion ZdSound '/^(check ZdSound$/,$s/(KDen L ty env)/(KDen L term env)/'
change_conclusion ZdSound '/^(check ZdSound$/,$s/(node (word Pk3) x y F j G m v)/(node (word Pk3) y x F j G m v)/'
change_conclusion ZcCharged '/^(check ZcCharged$/,/^(check ZcEmpty$/s/(body mem c)/(body mem old)/'
change_conclusion ZcModulo '/^(check ZcModulo$/,/^(check ZcModZero$/s/(ZcMul q y p)/(ZcMul q x p)/'
change_conclusion ZcCode '/^(check ZcCode$/,/^(check ZcIndexed$/s/(CxAdd max n s/(CxAdd max m s/'
change_conclusion ZcExec '/^(check ZcExec$/,/^(check ZcTraces$/s/(BiEq (BiS c) b)/(BiEq c b)/'
change_conclusion ZcHistory '/^(check ZcHistory$/,/^(check ZcSound$/s/(G (ptr j)) (F (ptr j))/(G (ptr j)) (F slot)/'
change_conclusion ZcSound '/^(check ZcSound$/,$s/(idx (word i)) (idx x) (idx y)/(idx (word i)) (idx y) (idx x)/'
change_conclusion ZcSound '/^(check ZcSound$/,$s/(F (ptr j)) (word (buffer j))/(F (ptr j)) (word (data j))/'
change_conclusion ZcSound '/^(check ZcSound$/,$s/(McDecode d (view G))/(McDecode d (view F))/'
change_conclusion ZbInit '/^(check ZbInit$/,/^(check ZbLinks$/s/(McWordEq (h slot) McZero)/(McWordEq (h slot) (h slot))/'
change_conclusion ZbColumns '/^(check ZbColumns$/,/^(check ZbRead$/s/(addr H j)/(addr H k)/'
change_conclusion ZbPrefixOk '/^(check ZbPrefixOk$/,/^(check ZbZero$/s/(CxExit H b (H slot))/(CxExit H b (h slot))/'
change_conclusion ZbSound '/^(check ZbSound$/,$s/(IaInit slots max bc bn buffer dc dn data)/(IaInit slots max dc dn data bc bn buffer)/'
change_conclusion ZbSound '/^(check ZbSound$/,$s/(EzEdit (DzMemory raw idx) key (view A) (view B))/(EzEdit (DzMemory raw idx) key (view B) (view A))/'
change_conclusion ZbSound '/^(check ZbSound$/,$s/(I KNil term ty)/(I KNil ty term)/'
change_conclusion ZbSound '/^(check ZbSound$/,$s/(KDen L ty env)/(KDen L term env)/'
change_conclusion ZaBorn '/^(check ZaBorn$/,/^(check ZaStart$/s/(McWordEq x (h slot))/(McWordEq y (h slot))/'
change_conclusion ZaHistoryBound '/^(check ZaHistoryBound$/,/^(check ZaCounter$/s/(BiLe i (idx (G slot)))/(BiLt i (idx (G slot)))/'
change_conclusion ZaCounter '/^(check ZaCounter$/,/^(check ZaSound$/s/(BiS (idx (A slot)))/(idx (A slot))/'
change_conclusion ZaSound '/^(check ZaSound$/,$s/(McFresh (view A) (view B) v)/(McFresh (view B) (view A) v)/'
change_conclusion ZaSound '/^(check ZaSound$/,$s/(P (CxPut pick A slot (word i)))/(P A)/'
change_conclusion ZaSound '/^(check ZaSound$/,$s/(I KNil term ty)/(I KNil ty term)/'
change_conclusion ZaSound '/^(check ZaSound$/,$s/(KDen L ty env)/(KDen L term env)/'
change_conclusion ZzCode '/^(check ZzCode$/,/^(check ZzLimit$/s/node k (H slot) ty/node k (h slot) ty/'
change_conclusion ZzStored '/^(check ZzStored$/,/^(check ZzBound$/s/(McWordEq (A slot) v)/(McWordEq (h slot) v)/'
change_conclusion ZzOlder '/^(check ZzOlder$/,/^(check ZzStep$/s/(BiLt \(.*\) (BiS n))/(BiLt \1 n)/'
change_conclusion ZzFresh '/^(check ZzFresh$/,/^(check ZzSound$/s/(BiLt (idx (h (addr h/(BiLt (idx (B (addr B/'
change_conclusion ZzSound '/^(check ZzSound$/,$s/(ZzOccurs j (tree A s))/(ZzOccurs i (tree A s))/'
change_conclusion ZzSound '/^(check ZzSound$/,$s/limit q Pk3 f y/limit q Pk3 y f/'
change_conclusion ZzSound '/^(check ZzSound$/,$s/(I KNil term ty)/(I KNil ty term)/'
change_conclusion ZzSound '/^(check ZzSound$/,$s/(KDen L ty env)/(KDen L term env)/'
change_conclusion YzInjective '/^(check YzInjective$/,/^(check YzOpenBoth$/s/(BiLt b serial)/(BiLt f serial)/'
change_conclusion YzOpenBoth '/^(check YzOpenBoth$/,/^(check YzBodies$/s/(tree h u) v/(tree h t) v/'
change_conclusion YzBlockRead '/^(check YzBlockRead$/,/^(check YzKids$/s/(XzArg idx addr H y)/(XzArg idx addr h y)/'
change_conclusion YzSound '/^(check YzSound$/,$s/(fresh (word Pk3) domain A j B c a)/(fresh (word Pk3) domain A j B c domain)/'
change_conclusion YzSound '/^(check YzSound$/,$s/(BiLt (idx (A (addr A/(BiLt (idx (B (addr B/'
change_conclusion YzSound '/^(check YzSound$/,$s/(I KNil term ty)/(I KNil ty term)/'
change_conclusion YzSound '/^(check YzSound$/,$s/(KDen L ty env)/(KDen L term env)/'
change_conclusion XzTurnRead '/^(check XzTurnRead$/,/^(check XzRun$/s/(ok G n x)/(ok h b x)/'
change_conclusion XzLoopSafe '/^(check XzLoopSafe$/,/^(check XzEnter$/s/(McWordEq u root)/(McWordEq x root)/'
change_conclusion XzDisagreeSafe '/^(check XzDisagreeSafe$/,/^(check XzNegativeSafe$/s/(And (safe G)/(And (safe h)/'
change_conclusion XzEquality '/^(check XzEquality$/,/^(check XzSound$/s/Pk3 McYes/Pk3 McNo/'
change_conclusion XzSound '/^(check XzSound$/,$s/Pk16 Pk10 Pk10/Pk13 Pk10 Pk10/'
change_conclusion XzSound '/^(check XzSound$/,$s/cmp z tries a v done next/cmp z tries v a done next/'
change_conclusion XzSound '/^(check XzSound$/,$s/(I KNil term ty)/(I KNil ty term)/'
change_conclusion XzSound '/^(check XzSound$/,$s/(KDen L ty env)/(KDen L term env)/'
change_conclusion WzNode '/^(check WzNode$/,/^(check WzObserved$/s/(McLive U v)/(McLive S v)/'
change_conclusion WzObserved '/^(check WzObserved$/,/^(check WzBuild$/s/(buckets G i)/(buckets F i)/'
change_conclusion WzSound '/^(check WzSound$/,$s/(view F) (buckets F) v (view G) (buckets G)/(view F) (buckets F) v (view G) (buckets F)/'
change_conclusion WzSound '/^(check WzSound$/,$s/limit h Pk10 f y/limit h Pk10 y f/'
change_conclusion WzSound '/^(check WzSound$/,$s/(I KNil term ty)/(I KNil ty term)/'
change_conclusion WzSound '/^(check WzSound$/,$s/(KDen L ty env)/(KDen L term env)/'
change_conclusion VzTrace '/^(check VzTrace$/,/^(check VzColdRead$/s/(node (word Pk10) f y F j G m v)/(node (word Pk10) f x F j G m v)/'
change_conclusion VzRebuild '/^(check VzRebuild$/,/^(check VzPublish$/s/(d (view F) f)/(d (view G) f)/'
change_conclusion VzSound '/^(check VzSound$/,$s/(VzCold word idx addr len max pick node rec s i A n B m v)/(VzCold word idx addr len max pick node rec s i B n B m v)/'
change_conclusion VzSound '/^(check VzSound$/,$s/(key (word Pk10) f y McZero)/(key (word Pk10) y f McZero)/'
change_conclusion VzSound '/^(check VzSound$/,$s/(I KNil term ty)/(I KNil ty term)/'
change_conclusion VzSound '/^(check VzSound$/,$s/(KDen L ty env)/(KDen L term env)/'
change_conclusion UzTrace '/^(check UzTrace$/,/^(check UzApp$/s/(BiS depth) H m G n/(BiS depth) h m G n/'
change_conclusion UzMoved '/^(check UzMoved$/,/^(check UzChecked$/s/(KApp (d S x) (d T y))/(KApp (d T x) (d T y))/'
change_conclusion UzSound '/^(check UzSound$/,$s/(UxBlock word idx addr len max cmp x y z)/(UxBlock word idx addr len max cmp y x z)/'
change_conclusion UzSound '/^(check UzSound$/,$s/(UzPair BiZ BiZ head a v/(UzPair BiZ Pk1 head a v/'
change_conclusion UzSound '/^(check UzSound$/,$s/(key k x y McZero)/(key k y x McZero)/'
change_conclusion UzSound '/^(check UzSound$/,$s/(I KNil term ty)/(I KNil ty term)/'
change_conclusion UzSound '/^(check UzSound$/,$s/(KDen L ty env)/(KDen L term env)/'
change_conclusion TzSound '/^(check TzSound$/,$s/(TzPair BiZ BiZ head a v)/(TzPair BiZ BiZ head v a)/'
change_conclusion TzSound '/^(check TzSound$/,$s/(CxIf (McWordEq a v) (CxSome McZero)/(CxIf (McWordEq a a) (CxSome McZero)/'
change_conclusion TzSound '/^(check TzSound$/,$s/(I KNil term ty)/(I KNil ty term)/'
change_conclusion TzSound '/^(check TzSound$/,$s/(KDen L ty env)/(KDen L term env)/'
change_conclusion TzDirect '/^(check TzDirect$/,/^(check TzEmpty$/s/h (BiS BiZ) (CxExit h BiZ McZero)/h (BiS BiZ) (CxExit h Pk1 McZero)/'
change_conclusion TzEmpty '/^(check TzEmpty$/,/^(check TzSound$/s/head a v depth h BiZ G n/head a v depth h Pk1 G n/'
change_conclusion SzSound '/^(check SzSound$/,$s/(let ty (d (view E) w)/(let ty (d (view h) w)/'
change_conclusion SzSound '/^(check SzSound$/,$s/(I KNil term ty)/(I KNil ty term)/'
change_conclusion SzSound '/^(check SzSound$/,$s/(mem (KDen L term env) (KDen L ty env))/(mem (KDen L ty env) (KDen L term env))/'
change_conclusion SzSound '/^(check SzSound$/,$s/(equal a v BiZ U i G j)/(equal v a BiZ U i G j)/'
change_conclusion SzMiss '/^(check SzMiss$/,/^(check SzHitRead$/s/(BiEq b (BiS mid))/(BiEq b mid)/'
change_conclusion SzHitRead '/^(check SzHitRead$/,/^(check SzHit$/s/(P h mid (h (ptr q)))/(P h b (h (ptr q)))/'
change_conclusion SzTrace '/^(check SzTrace$/,$s/(infer x (BiS depth) h b U j ft)/(infer y (BiS depth) h b U j ft)/'
change_conclusion SzTrace '/^(check SzTrace$/,$s/(equal a v BiZ V p G l)/(equal a v BiZ H p G l)/'
change_conclusion SzTrace '/^(check SzTrace$/,$s/(let q (FsSix (idx t))/(let q (FxFive (idx t))/'
change_conclusion SzApplyRule '/^(check SzApplyRule$/,$s/(C KNil a v)/(C KNil v a)/'
change_conclusion QzSound '/^(check QzSound$/,$s/(let q (FsSix (idx y))/(let q (FxFive (idx y))/'
change_conclusion QzSound '/^(check QzSound$/,$s/(McWordEq (V q) (V (BiS (idx f))))/(McWordEq (V q) (V (BiS (BiS (idx f)))))/'
change_conclusion QzSound '/^(check QzSound$/,$s/(KDen L (d (view G) v) r)/(KDen L (d (view G) t) r)/'
change_conclusion OzComputed '/^(check OzComputed$/,$s/(R KNil (d S t) (KSort (UvSucc UvZero)))/(R KNil (d S t) (KSort UvZero))/'
change_conclusion OzComputed '/^(check OzComputed$/,$s/(E KNil (d S t) (KSort UvZero))/(E KNil (d S t) (KSort (UvSucc UvZero)))/'
change_conclusion OzComputed '/^(check OzComputed$/,$s/(mem (KDen L (d S t) r) (KDen L (KSort (UvSucc UvZero)) r))/(mem (KDen L (d S t) r) (KDen L (KSort UvZero) r))/'
change_conclusion NzComputed '/^(check NzComputed$/,$s/(P t BiZ h b G n y)/(P t BiZ h b G n x)/'
change_conclusion NzComputed '/^(check NzComputed$/,$s/(McWordEq (G slot) y)/(McWordEq (G slot) t)/'
change_conclusion NzComputed '/^(check NzComputed$/,$s/(mem (KDen L (d S t) r) (KDen L a r))/(mem (KDen L (d S t) r) (KDen L (d S y) r))/'
change_conclusion NzSound '/^(check NzSound$/,$s/(NzDemand D d view word idx addr rec s i A j)/(NzDemand D d view word idx addr rec s i B j)/'
change_conclusion NzSound '/^(check NzSound$/,$s/(E KNil (d (view h) t) (d (view G) v))/(E KNil (d (view G) t) (d (view G) v))/'
change_conclusion NzSound '/^(check NzSound$/,$s/(KDen L (d (view G) v) r)/(KDen L (d (view h) v) r)/'
change_conclusion MzComputed '/^(check MzComputed$/,$s/(P (KPi A A)) (P (d (view G) v))/(P (KPi A A)) (P (d (view G) x))/'
change_conclusion MzComputed '/^(check MzComputed$/,$s/(R KNil (KLam A KTop) (KPi A A))/(R KNil (KLam A A) (KPi A A))/'
change_conclusion MzComputed '/^(check MzComputed$/,$s/(KIn (KDen L) (KStack L) KNil (KLam A KTop) (KPi A A))/(KIn (KDen L) (KStack L) KNil (KLam A KTop) (KPi A KTop))/'
change_conclusion MzClosed '/^(check MzClosed$/,/^(check MzOlder$/s/(BqQuote p a j u y)/(BqQuote p a j t y)/'
change_conclusion MzSound '/^(check MzSound$/,$s/(R KNil (KLam (d (view B) x) (d (view B) y)) (d (view G) v))/(R KNil (KLam (d (view B) x) (d (view J) w)) (d (view G) v))/'
change_conclusion MzSound '/^(check MzSound$/,$s/(KIn (KDen L) (KStack L) KNil (KLam (d (view B) x) (d (view B) y)) (d (view G) v))/(KIn (KDen L) (KStack L) KNil (KLam (d (view B) x) (d (view B) y)) (d (view h) t))/'
change_conclusion LzSound '/^(check LzSound$/,/^(check /s/(R KNil (KLam (d (view h) x) u) (d (view G) v))/(R KNil (KLam (d (view h) x) u) (d (view h) v))/'
change_conclusion LzSound '/^(check LzSound$/,/^(check /s/(KIn (KDen L) (KStack L) KNil (KLam (d (view h) x) u) (d (view G) v))/(KIn (KDen L) (KStack L) KNil (KLam (d (view h) x) u) (d (view G) t))/'
change_conclusion LzUndo '/^(check LzUndo$/,/^(check /s/(P (tree G u))/(P (tree G z))/'
change_conclusion KzSub '/^(check KzSub$/,/^(check /s/(BqQuote p a g w (d U z))/(BqQuote p a g w (d S z))/'
change_conclusion KzSound '/^(check KzSound$/,/^(check /s/(E KNil (d (view h) t) (d (view G) v))/(E KNil (d (view h) t) (d (view G) t))/'
change_conclusion KzSound '/^(check KzSound$/,/^(check /s/(KDen L (d (view G) v) r)/(KDen L (d (view h) v) r)/'
change_conclusion KxOpened '/^(check KxOpened$/,/^(check KxRefine$/s/(E g (KSub y x) v)/(E g (KSub x y) v)/'
change_conclusion JzFinish '/^(check JzFinish$/,/^(check /s/(MmPath D KNil d S W)/(MmPath D KNil d S V)/'
change_conclusion JzSound '/^(check JzSound$/,/^(check /s/(KDen L (d (view G) v) r)/(KDen L (d (view h) v) r)/'
change_conclusion DzComputed '/^(check DzComputed$/,/^$/s/(KsMember h (e U t) (e U v))/(KsMember h (e U v) (e U t))/'
change_conclusion DzObserved '/^(check DzObserved$/,/^$/s/(KxHas (KsLookup T) KNil (e S t) (e U v))/(KxHas (KsLookup T) KNil (e S v) (e U t))/'
change_conclusion EzComputed '/^(check EzComputed$/,/^$/s/(KxHas (KsLookup T) KNil (e U t) (e U v))/(KxHas (KsLookup T) KNil (e U v) (e U t))/'
change_conclusion EzObserved '/^(check EzObserved$/,/^$/s/(KsMember h (e S t) (e U v))/(KsMember h (e U v) (e S t))/'
change_conclusion FxObserved '/^(check FxObserved$/,/^$/s/(KsMember h (e U t) (e U v))/(KsMember h (e U v) (e U t))/'
change_conclusion FxComputed '/^(check FxComputed$/,/^$/s/(KxHas (KsLookup T) KNil (e S t) (e U v))/(KxHas (KsLookup T) KNil (e U v) (e S t))/'
change_conclusion FySound '/^(check FySound$/,/^$/s/(NuPlain h d m key flag word init T count used U proofs/(NuPlain h d m key flag word init T count used init proofs/'
change_conclusion FySound '/^(check FySound$/,/^$/s/(NuCert h d m key flag word init T count l r base/(NuCert h d m key flag word init T count r l base/'
change_conclusion HzRun '/^(check HzRun$/,/^$/s/(raw (view next) (BiS (idx y))) v)/(raw (view next) (BiS (idx y))) t)/'
change_conclusion HzSound '/^(check HzSound$/,/^$/s/(NuPlain h d m key flag word init T count used U proofs/(NuPlain h d m key flag word init T count used init proofs/'
change_conclusion HzSound '/^(check HzSound$/,/^$/s/(NuCert h d m key flag word init T count l r base/(NuCert h d m key flag word init T count r l base/'
change_conclusion HzComputed '/^(check HzComputed$/,/^$/s/(R KNil (d T x) (KSort (levels v)))/(R KNil (KSort (levels v)) (d T x))/'
change_conclusion HzComputed '/^(check HzComputed$/,/^$/s/(KsMember H (d T x) (KSort (levels v)))/(KsMember H (KSort (levels v)) (d T x))/'
mutate block-table '/^(thm EzBase$/,/^  (fn th /s/(IlAccess h d init A)/(IlAccess h d init word)/' EzBase
mutate block-code '/^(thm EzDeclared$/,/^  (fn inj /s/X (d S v)/(d S v) X/' EzDeclared
mutate block-range '/^(thm EzWrap$/,/^  (fn inj /s/(at (BiS n) BiZ)/(at n BiZ)/' EzWrap
mutate block-prefix '/^(thm EzPrior$/,/^  (fn at /s/(FvSlice at G i)/(FvSlice at G N)/' EzPrior
mutate block-last '/^(thm EzWrite$/,/^  (fn raw /s/(FvSlice at G n)/(FvSlice at F n)/' EzWrite
mutate block-double '/^(def EzGrow /,/^(def EzReserve /s/(PdPlus cap cap twice)/(PdPlus cap need twice)/' EzOneWord
mutate block-copy '/^(thm EzReserved$/,/^  (fn A /s/(BiLt j n)/(BiLt j need)/' EzReserved
mutate block-position '/^(thm EzUndo$/,/^  (fn inj /s/(G a) x/(G (BiS a)) x/' EzUndo
mutate block-memo '/^(def EzBlock /,/^(thm EzBlockRead$/s/(r Rw6)/(r Rw5)/' EzBlockRead
mutate block-offset '/^(thm EzAligned$/,/^  (fn at /s/(DzRow G (at n BiZ))/(DzRow G (at n Pk1))/' EzAligned
mutate block-moved '/^(def EzAppend /,/^(thm EzAppended$/s/(EzBlock H a r G actual)/(EzBlock F a r G actual)/' EzAppended
mutate stored-length '/^(thm EzLayout$/,/^  (fn raw /s/(FvAddr word at) n/(FvAddr word at) (BiS n)/' EzLayout
mutate stored-bounds '/^(thm EzAdded$/,/^(def EzKept /s/(layout (BiS n) G U post)/(layout n G U post)/' EzAdded
mutate stored-link '/^(thm EzEdited$/,/^(thm EzMemo$/s/(link (RwPointer U)/(second (RwPointer U)/' EzEdited
mutate stored-memo '/^(thm EzMemo$/,/^(def EzEffect /s/(IcRow m S U t v x write live/(IcRow m S U t v t write live/' EzMemo
mutate stored-fresh '/^(thm EzGrowStep$/,/^  (fn inj /s/(RwPointer S p)/(RwPointer U p)/' EzGrowStep
mutate stored-edit '/^(thm EzChange$/,/^  (fn m /s/(RwLinks m Rw7 S)/(RwLinks m Rw7 U)/' EzChange
mutate stored-bridge '/^(thm EzBridge$/,/^  (fn d /s/(McPrefix init S)/(McPrefix S init)/' EzBridge
mutate stored-lookup '/^(thm EzLookup$/,/^  (fn inj /s/(DzAgree d e init S)/(DzAgree d e init init)/' EzLookup
mutate trail-search '/^(thm EzSearch$/,/^  (fn m /s/RwSGate k x y/RwSGate k y x/' EzSearch
mutate trail-back '/^(thm EzMore$/,/^(thm EzNext$/s/DzRestrict e S U/DzRestrict e U S/' EzMore
mutate trail-arguments '/^(thm EzNext$/,/^  (fn inj /s/ErStore k x y/ErStore k y x/' EzNext
mutate trail-chain '/^(thm EzWalk$/,/^  (fn inj /s/(RwLinks m Rw7 init)/(RwLinks m Rw7 B)/' EzWalk
mutate trail-decoder '/^(thm EzNode$/,/^  (fn inj /s/(McDecode d U)/(McDecode d S)/' EzNode
mutate trail-fields '/^(thm EzNode$/,/^(thm EzFollow$/s/(new V addr n l f p/(new V addr n f l p/' EzNode
mutate trail-children '/^(thm EzFollow$/,/^  (fn inj /s/(McOlder B /(McOlder S /' EzFollow
mutate trail-call '/^(thm EzRealize$/,/^  (fn inj /s/word i x y B t S/word i x y init t S/' EzRealize
mutate trail-load '/^(thm EzRealize$/,/^  (fn inj /s/(IaLoad e m key flag init S)/(IaLoad e m key flag S init)/' EzRealize
mutate trail-before '/^(thm EzBefore$/,/^(thm EzPresent$/s/^              pre)/              post)/' EzBefore
mutate trail-room '/^(thm EzPresent$/,/^  (fn inj /s/(DzRange raw key flag word at N buf S)/(DzRange raw key flag word at room buf S)/' EzPresent
mutate physical-initial '/^(thm EzResume$/,/^  (fn th /s/(McDecode d init)/(McDecode d B)/' EzResume
mutate physical-emitted '/^(thm EzSelect$/,/^  (fn th /s/(PnArena e m key flag word)/(PnArena d m key flag word)/' EzSelect
mutate physical-index '/^(thm EzSelect$/,/^  (fn th /s/(IlLookup A Pk11 Pk13 x j (A j))/(IlLookup A Pk11 Pk13 x j (A x))/' EzSelect
mutate physical-carry '/^(thm EzCarry$/,/^  (fn d /s/(DzAgree d e init U)/(DzAgree d e U init)/' EzCarry
mutate physical-target '/^(thm EzObserved$/,/^  (fn th /s/(McWordEq v (A j))/(McWordEq v t)/' EzObserved
mutate physical-finish '/^(thm EzObserved$/,/^  (fn th /s/(IaLoad e m key flag init U)/(IaLoad e m key flag U init)/' EzObserved
mutate physical-history '/^(thm EzObserved$/,/^  (fn th /s/(DzAgree d e init U)/(DzAgree d e U U)/' EzObserved
mutate physical-cache '/^(thm EzComputed$/,/^  (fn th /s/(CxOk code next (BiS n)/(CxOk code heap (BiS n)/' EzComputed
mutate physical-cell '/^(thm EzComputed$/,/^  (fn th /s/(CyStore pick ptr (idx t) heap v)/(CyStore pick ptr (idx v) heap v)/' EzComputed
mutate physical-result '/^(thm EzComputed$/,/^  (fn th /s/(McWordEq v (A j))/(McWordEq v (A x))/' EzComputed
mutate bucket-zero '/^(thm ExInitial$/,/^  IaPointers/s/(word (B i))/(word i)/' ExInitial
mutate bucket-copy '/^(thm ExCarry$/,/^  (fn S /s/(McPrefix S U)/(McPrefix U S)/' ExCarry
mutate bucket-publish '/^(thm ExPublish$/,/^  (fn S /s/(FvStore D L h t E)/(FvStore E L h t D)/' ExPublish
mutate bucket-offset '/^(def ExScan /,/^(thm ExSearch$/s/(buf (BiS (FsSix (idx i))))/(buf (FsSix (idx i)))/' ExSearch
mutate bucket-second '/^(def ExScan /,/^(thm ExSearch$/s/(leftOk i) (Not (rightOk i))/(Not (rightOk i))/' ExSearch
mutate bucket-new '/^(thm ExLarger$/,/^  (fn inj /s/(McLive U (FvAddr word at n))/(McLive S (FvAddr word at n))/' ExLarger
mutate bucket-retain '/^(thm ExRetain$/,/^  (fn m /s/(ExTable S L F)/(ExTable S L (fn i BiI (F BiZ)))/' ExRetain
mutate bucket-link '/^(def ExLog /,/^(thm ExRetain$/s/(ErStore k x y l f (F h))/(ErStore k x y l f (G h))/' ExFollow
mutate bucket-position '/^(thm ExFollow$/,/^  (fn inj /s/(ExTable B L E)/(ExTable B L D)/' ExFollow
mutate bucket-start '/^(thm ExBoot$/,/^  (fn inj /s/(ExTable init L F)/(ExTable init L A)/' ExBoot
mutate route-published '/^(thm ExRoute$/,/^  (fn inj /s/(ExTable U L E)/(ExTable U L D)/' ExRoute
mutate route-step '/^(thm ExRoute$/,/^  (fn inj /s/(BiLt h L)/(BiLt L h)/' ExRoute
mutate route-array '/^(thm ExReady$/,/^  (fn inj /s/at L init F B D/at L init G B D/' ExReady
mutate route-resume '/^(thm ExEnd$/,/^  (fn raw /s/(ExTable (view heap) L G)/(ExTable (view heap) N G)/' ExEnd
mutate route-key '/^(thm ExObserved$/,/^  (fn th /s/Pk13 (word x) McZero B D/Pk13 McZero (word x) B D/' ExObserved
mutate route-typed '/^(thm ExObserved$/,/^  (fn th /s/(IcClaim h e T S U t v)/(IcClaim h e T S U v t)/' ExObserved
mutate route-read '/^(thm ExComputed$/,/^  (fn th /s/(heap (rp j))/(heap (rp q))/' ExComputed
mutate route-charge '/^(thm ExComputed$/,/^  (fn th /s/(CxExit next n v)/(CxExit next (BiS n) v)/' ExComputed
mutate fillrow-key '/^(thm FxSeed$/,/^(thm FxSentinel$/s/(clear Pk2 l2)/(clear Pk1 l1)/' FxSeed
mutate fillrow-top '/^(thm FxSentinel$/,/^(thm FxEmpty$/s/(McUnfold d s McZero read live)/(DzTop d s read)/' FxSentinel
mutate fillrow-head '/^(thm FxEmpty$/,/^(thm FxFirst$/s/(block McHeadAt head)/(block McHeadAt typ)/' FxEmpty
mutate fillrow-cell '/^(thm FxEmpty$/,/^(thm FxFirst$/s/(only cell live /(only a live /' FxEmpty
mutate fillrow-first '/^(thm FxFirst$/,/^  (fn D /s/(McDecode d S)/(IaOnly S)/' FxFirst
mutate fillrow-layout '/^(thm FxOne$/,/^  (fn inj /s/(RwLayout S (FvAddr word at) Pk1)/(RwLayout S (FvAddr word at) Pk2)/' FxOne
mutate fillrow-columns '/^(thm FxFields$/,/^  (fn raw /s/(RwMemo Rw5 Rw6 flag/(RwMemo Rw6 Rw5 flag/' FxFields
mutate fillrow-size '/^(thm FxBlank$/,/^  (fn flag /s/(IaDone IaEight max cap n D)/(IaDone Pk6 max cap n D)/' FxBlank
mutate fillrow-edit '/^(thm FxClear$/,/^  (fn inj /s/(McEdit S U McNone)/(McEdit U S McNone)/' FxClear
mutate fillrow-link '/^(thm FxClear$/,/^  (fn inj /s/(RwLinks m Rw7 S)/(RwLinks m Rw6 S)/' FxClear
mutate loadphase-cap '/^(thm FxInitial$/,/^(thm FxJoin$/s/FxOne inj sep word at S dn stride/FxOne inj sep word at S dc stride/' FxInitial
mutate loadphase-array '/^(thm FxJoin$/,/^  (fn raw /s/(log T E U F)/(log T D U F)/' FxJoin
mutate loadphase-depth '/^(thm FxAdvance$/,/^  (fn D /s/(BiEq LtSynth BiZ)/(BiEq LtSynth Pk1)/' FxAdvance
mutate loadphase-start '/^(thm FxAdvance$/,/^  (fn D /s/(MmReach D KNil d T)/(MmReach D KNil d r)/' FxAdvance
mutate loadphase-head '/^(thm FxAdvance$/,/^  (fn D /s/(MmHead D KNil d b r top W)/(MmHead D KNil d b T top W)/' FxAdvance
mutate loadphase-log '/^(thm FxLog$/,/^  (fn raw /s/(ExLog raw key flag word idx at L init D B E)/(ExLog raw key flag word idx at L init E B D)/' FxLog
mutate loadphase-noop '/^(thm FxNext$/,/^  (fn init /s/(McEdit S U McNone)/(McEdit S U (McOne McI McZero McZero))/' FxNext
mutate loadphase-load '/^(def FxBack /,/^(thm FxSegment$/s/(IaLoad d m key flag S T)/(IaLoad d m key flag T S)/' FxSegment
mutate loadphase-reverse '/^(thm FxWalk$/,/^  (fn inj /s/(FxQuiet init B)/(FxQuiet B init)/' FxWalk
mutate loadphase-link '/^(thm FxWalk$/,/^  (fn inj /s/(FxHere m L init D)/(FxHere m L init E)/' FxWalk
mutate regfold-root '/^(thm FxBegin$/,/^  (fn raw /s/(McBlank start McZero)/(McBlank start (word Pk1))/' FxBegin
mutate regfold-array '/^(thm FxRenew$/,/^  (fn inj /s/(heads S) T (heads T)/(heads T) T (heads T)/' FxRenew
mutate regfold-end '/^(thm FxParse$/,/^  (fn inj /s/(FxBack m key flag S T)/(FxBack m key flag T S)/' FxParse
mutate regfold-before '/^(thm FxFacts$/,/^  (fn raw /s/(McDecode d S)/(McDecode d start)/' FxFacts
mutate regfold-rule '/^(thm FxPushed$/,/^  (fn A /s/(LtRule a b u)/(LtRule b a u)/' FxPushed
mutate regfold-slot '/^(def FxPush /,/^(thm FxBranches$/s/(FvStore moved (BiS n) n x B)/(FvStore moved (BiS n) (BiS n) x B)/' FxPushed
mutate regfold-invariant '/^(thm FxThread$/,/^$/s/live5 run6 goal/live4 run6 goal/' FxThread
mutate regfold-decoder '/^(thm FxThread$/,/^$/s/(prev8 d built dec8 target/(prev8 d built dec9 target/' FxThread
mutate regfold-order '/^(thm FxThread$/,/^$/s/done8 done9 done10 done11/done8 done10 done9 done11/' FxThread
mutate fiveword-reflex '/^(thm FxRefl$/,/^  (fn D /s/(MmOpen D KNil d S McW t t)/(MmOpen D KNil d S McI t t)/' FxRefl
mutate fiveword-self '/^(thm FxSelf$/,/^  (fn D /s/(McDecode d U)/(McDecode d S)/' FxSelf
mutate fiveword-pointer '/^(thm FxHit$/,/^  (fn D /s/(McPointer McHeadAt S t v)/(McPointer McTypeAt S t v)/' FxHit
mutate fiveword-offset '/^(thm FxHeadHit$/,/^  (fn raw /s/(BiS (BiS (FgThird (idx t))))/(FsSix (idx t))/' FxHeadHit
mutate fiveword-flag '/^(thm FxNonproof$/,/^  (fn m /s/(m S t Rw5)/(m S t Rw6)/' FxNonproof
mutate fiveword-head '/^(def FxHeadRows /,/^(thm FxHeadCell$/s/(m U x Rw5) t)/(m U x Rw6) t)/' FxHeadCell
mutate fiveword-image '/^(thm FxHeadEdit$/,/^  (fn m /s/(RwLinks m Rw7 S)/(RwLinks m Rw6 S)/' FxHeadEdit
mutate fiveword-cell '/^(def FxFive /s/(BiS (BiS (FgThird i)))/(BiS (BiS (BiS (FgThird i))))/' FxFiveStore
mutate fiveword-apart '/^(def FxKept /,/^(thm FxFiveStore$/s/(JwApart i n j Pk5)/(JwApart i n j Pk6)/' FxFiveStore
mutate fiveword-pair '/^(thm FxPair$/,/^  (fn P /s/(DzMemory raw idx U x)/(DzMemory raw idx S x)/' FxPair
mutate fiveword-match '/^(thm FxConserve$/,/^  (fn inj /s/(FxRow x t /(FxRow t x /' FxConserve
mutate headpath-start '/^(thm FxResult$/,/^  (fn D /s/(MmReach D KNil d T)/(MmReach D KNil d r)/' FxResult
mutate headpath-depth '/^(def FxTest /,/^(thm FxResult$/s/(BiEq LtSynth BiZ)/(BiEq LtSynth (BiS BiZ))/' FxInferred
mutate headpath-live '/^(thm FxLive$/,/^  (fn m /s/(McLive r b)/(McLive T b)/' FxLive
mutate headpath-reverse '/^(thm FxAfter$/,/^  (fn D /s/(MmHead D KNil d t S v U)/(MmHead D KNil d t U v S)/' FxAfter
mutate headpath-store '/^(thm FxStored$/,/^  (fn inj /s/(FxFive (idx t))/(FsSix (idx t))/' FxStored
mutate headpath-view '/^(thm FxStored$/,/^(thm FxSame$/s/(keys G U post)/(keys F S pre)/' FxStored
mutate headpath-hit '/^(thm FxSame$/,/^  (fn raw /s/S (heads S) S (heads S)/S (heads S) S (raw S)/' FxSame
mutate headpath-bucket '/^(thm FxChange$/,/^(def FxFinal /s/(change S V (heads S) start edit)/(change S V (heads V) start edit)/' FxChange
mutate headpath-flag '/^(thm FxCold$/,/^  (fn inj /s/(flag (raw U /(flag (raw S /' FxCold
mutate headpath-nonzero '/^(def FxStop /,/^(thm FxStopped$/s/(Not (McWordEq z McZero))/(McWordEq z McZero)/' FxStopped
mutate headpath-sort '/^(thm FxStopped$/,/^  (fn inj /s/(raw U (idx v))/(raw S (idx v))/' FxStopped
mutate headpath-read '/^(thm FxStopped$/,/^  (fn inj /s/(word Pk1) p)/(word Pk2) p)/' FxStopped
mutate registration-join '/^(thm FxReturned$/,/^(thm FxRun$/s/(IlJoin d m key flag T r W prefix tail)/(IlJoin d m key flag T r W tail prefix)/' FxReturned
mutate registration-decoder '/^(thm FxReturned$/,/^(thm FxRun$/s/(head d end (FxInferred/(head d middle (FxInferred/' FxReturned
mutate registration-head '/^(thm FxRun$/,/^  (fn inj /s/(FxStop raw key flag word idx at heads r b top W)/(FxStop raw key flag word idx at heads T b top W)/' FxRun
mutate registration-prior '/^(thm FxRun$/,/^  (fn inj /s/T (heads T) r (heads r)/T (heads T) r (heads T)/' FxRun
mutate registration-parser '/^(def FxRead /,/^(def FxCall /s/(IaGood d m S)/(IaGood d m T)/' FxStep
mutate registration-text '/^(def FxCall /,/^(thm FxStep$/s/(lit s BiZ z)/(lit s Pk1 z)/' FxStep
mutate registration-push '/^(def FxCall /,/^(thm FxStep$/s/(FxPush A n cap max a B next)/(FxPush A n cap max b B next)/' FxStep
mutate registration-sort '/^(def FxCall /,/^(thm FxStep$/s/(raw W (idx top))/(raw W (idx b))/' FxStep
mutate registration-pool '/^(thm FxBoot$/,/^  (fn inj /s/at init A L (heads init)/at init A L (heads start)/' FxBoot
mutate registration-batch '/^(thm FxBoot$/,/^  (fn inj /s/(IlBatch op start init A cap)/(IlBatch op init start A cap)/' FxBoot
mutate registration-rows '/^(def FxStart /,/^(thm FyPrepared$/s/(word (D i))/(word (D BiZ))/' FyPrepared
mutate registration-later '/^(thm FyPrepared$/,/^  (fn inj /s/(FyReady h raw key flag word idx names at init A L F)/(FyReady h raw key flag word idx names at init A L (raw init))/' FyPrepared
mutate registration-closed '/^(thm FxLoaded$/,/^  (fn inj /s/(McDecode d init)/(McDecode DzBase init)/' FxLoaded
mutate reconstructed-decoder '/^(thm FxObserved$/,/^(thm FxComputed$/s/(use d built dec reach/(use DzBase built dec reach/' FxObserved
mutate reconstructed-agree '/^(thm FxObserved$/,/^  (fn th /s/(DzAgree d e init U)/(DzAgree d e B U)/' FxObserved
mutate reconstructed-replay '/^(thm FxObserved$/,/^  (fn th /s/(IcClaim h e T U U t v)/(IcClaim h e T U S t v)/' FxObserved
mutate reconstructed-boot '/^(thm FxComputed$/,$s/rank bound profile start log/rank bound profile begin log/' FxComputed
mutate reconstructed-heap '/^(thm FxComputed$/,/^  (fn th /s/(CxOk code next (BiS n)/(CxOk code heap (BiS n)/' FxComputed
mutate reconstructed-return '/^(thm FxComputed$/,/^  (fn th /s/(McWordEq v (A j))/(McWordEq t (A j))/' FxComputed
mutate commandlog-mode '/^(def FyCall /,/^(thm FyVisible$/s/(Or (Not mode) mode)/(Or (Not mode) (Not mode))/' FyVisible
mutate commandlog-cert '/^(thm FyVisible$/,/^(thm FyLater$/s/(cert used U proofs yes run)/(cert used init proofs yes run)/' FyVisible
mutate commandlog-decoder '/^(thm FyLater$/,/^(thm FyLoaded$/s/(back d built read R/(back DzBase built read R/' FyLater
mutate commandlog-load '/^(thm FyLater$/,/^(thm FyLoaded$/s/(give d built read start load table)/(give d built start read load table)/' FyLater
mutate commandlog-initial '/^(thm FyLoaded$/,/^(thm FySound$/s/(replay d built read R/(replay d built end R/' FyLoaded
mutate commandlog-vector '/^(thm FyLoaded$/,/^  (fn th /s/(IlTable h d init A)/(IlTable h d init G)/' FyLoaded
mutate commandlog-end '/^(thm FySound$/,$s/(call d built finish initial/(call d built initial finish/' FySound
mutate commandlog-branch '/^(thm FySound$/,$s/(FyVisible h d m/(FyVisible h DzBase m/' FySound
mutate incoming-read '/^(thm GzRead$/,/^(thm GzFirst$/s/R n S A cap zero part cover/R cap S A n zero part cover/' GzRead
mutate incoming-first '/^(thm GzFirst$/,/^(def GzProbe /s/(FxFacts raw key flag word idx at L heads D start start d/(FxFacts raw key flag word idx at L heads D start start DzBase/' GzFirst
mutate incoming-count '/^(def GzProbe /,/^(thm GzTest$/s/(IgPrefix h d m key flag S A n)/(IgPrefix h d m key flag S A (BiS n))/' GzTest
mutate incoming-parse '/^(thm GzTest$/,/^(def GzCall /s/(prefix d built before)/(prefix d built current)/' GzTest
mutate incoming-array '/^(def GzCall /,/^(thm GzDirect$/s/key flag S A n T a b r/key flag S B n T a b r/' GzDirect
mutate incoming-step '/^(thm GzSequence$/,/^(def GzAt /s/part10 cover10 inv10 run11/part10 cover10 inv9 run11/' GzSequence
mutate incoming-order '/^(thm GzSequence$/,/^(def GzAt /s/call9 call10 call11)/call9 call11 call10)/' GzSequence
mutate incoming-prior '/^(thm GzStep$/,$s/(valid d built read)/(valid d built end)/' GzStep
mutate ruleprefix-limit '/^(thm GzBatch$/,/^(def GzStart /s/start F size good/start F nat good/' GzBatch
mutate ruleprefix-first '/^(thm GzBatch$/,/^(def GzStart /s/(GzFirst h raw key flag word idx at L heads max start F size good)/(GzFirst h raw key flag word idx at L heads max start A size good)/' GzBatch
mutate ruleprefix-end '/^(def GzStart /,/^(thm GzAdapt$/s/(P (heads init))/(P (heads start))/' GzAdapt
mutate ruleprefix-buckets '/^(thm GzSound$/,/^  (fn th /s/L init F U G/L init G U F/' GzSound
mutate ruleprefix-loop '/^(thm GzSound$/,/^  (fn th /s/T count used U proofs input s len/T count used init proofs input s len/' GzSound
mutate headguard-limit '/^(def HmHeadLimit /s/(FgP1024 (FgP1024 FgLimit))/(FgP1024 FgLimit)/' HmEnter
mutate headguard-loose '/^(def HmGuard /,/^(thm HmEnter$/s/(CxAdd max a Pk3/(CxAdd max a Pk2/' HmEnter
mutate headguard-pay '/^(def HmGuard /,/^(thm HmEnter$/s/(CxSub max before Pk1/(CxSub max before Pk2/' HmEnter
mutate headguard-reload '/^(def HmMemo /,/^(def HmWrite /s/(CxAdd max a Pk5 (fn r/(CxAdd max a Pk4 (fn r/' HmRead
mutate headguard-branch '/^(def HmMemo /,/^(def HmWrite /s/(CxIf (McWordEq saved McZero) miss/(CxIf (McWordEq McZero McZero) miss/' HmRead
mutate headguard-out '/^(thm HmStore$/,/^  (fn inj /s/(ok (CxPut pick h (ptr (FxFive a)) t) b t)/(ok h b t)/' HmStore
mutate headguard-tag '/^(def HzInspect /,/^(thm HzInspected$/s/(McWordEq k (word Pk1))/(McWordEq k (word BiZ))/' HzInspected
mutate headguard-index '/^(def HzInspect /,/^(thm HzInspected$/s/(CxAdd max (idx z) Pk1/(CxAdd max (idx z) BiZ/' HzInspected
mutate headguard-app '/^(thm HzTags$/,/^  (fn inj /s/(McWordEq k (word Pk1))/(McWordEq k (word Pk10))/' HzTags
mutate headguard-read '/^(thm HxRaw$/,/^  (fn raw /s/(F i)/(F BiZ)/' HxRaw
mutate headguard-dispatch '/^(def HzChoose /,/^(def HzMiss /s/(word Pk10)/(word Pk1)/' HzMissed
mutate headguard-address '/^(thm HxPut$/,/^  (fn inj /s/(CxPut pick heap (ptr q) t)/(CxPut pick heap q t)/' HxPut
mutate headguard-payload '/^(thm HzLevel$/,/^  (fn inj /s/(raw (view h) (BiS (idx z)))/(raw (view h) (idx z))/' HzLevel
mutate sortcall-tail '/^(def HxWrite /,/^(def HxHead /s/(CxSet pick ptr q t (CxSome t))/(CxSet pick ptr q t (CxSome McZero))/' HzCode
mutate sortcall-order '/^(def HxHead /,/^(def HxSortOf /s/(word HxLet)) bind/(word HxLet)) app/' HzCode
mutate sortcall-inspect '/^(def HxSortOf /,/^(thm HzCode$/s/(idx z) Pk1/(idx t) Pk1/' HzCode
mutate sortcall-fuel '/^(def HxSortOf /,/^(thm HzCode$/s/next mid ok no trap/next b ok no trap/' HzCode
mutate sortcall-read '/^(thm HzHit$/,/^  (fn raw /s/(h (ptr i)) S)/(h (ptr (idx t))) S)/' HzHit
mutate sortcall-tag '/^(def HzResult /,/^(def HzPost /s/(raw U (idx z))/(raw S (idx z))/' HzFinish
mutate sortcall-payload '/^(def HzResult /,/^(def HzPost /s/(raw U (BiS (idx z)))/(raw U (idx z))/' HzFinish
mutate sortcall-post '/^(thm HzDirect$/,/^(def HzReady /s/(arena h) (arena next)/(arena h) (arena h)/' HzDirect
mutate sortcall-value '/^(thm HzDirect$/,$s/HxPut inj sep pick ptr h len i t/HxPut inj sep pick ptr h len i McZero/' HzDirect
mutate sorttrace-miss '/^(thm HzProbe$/,/^(thm HzRun$/s/(let next (CxPut pick h (ptr i) t)/(let next (CxPut pick h (ptr i) McZero)/' HzProbe
mutate sorttrace-reload '/^(thm HzProbe$/,/^(thm HzRun$/s/(use h saved (HzHit/(use h t (HzHit/' HzProbe
mutate sorttrace-route '/^(thm HzProbe$/,/^(thm HzRun$/s/step R (use next t)/step R (use h t)/' HzProbe
mutate sorttrace-budget '/^(thm HzRun$/,/^(def HzTrace /s/body h b post/body h mid post/' HzRun
mutate sorttrace-closed '/^(thm HzRun$/,/^(def HzTrace /s/zero (RwTrans (raw S (FgThird a))/zero (RwTrans (raw S (FxFive a))/' HzRun
mutate sorttrace-heap '/^(thm HzRun$/,/^(def HzTrace /s/max S t b H fuel z/max S t b h fuel z/' HzRun
mutate sorttrace-sort '/^(thm HzRun$/,/^(def HzTrace /s/next mid v arena cost/next mid z arena cost/' HzRun
mutate sorttrace-input '/^(def HzTrace /,/^(thm HzTraceRead$/s/(P (view h) (view next))/(P (view next) (view next))/' HzTraceRead
mutate sorttrace-output '/^(def HzTrace /,/^(thm HzTraceRead$/s/(CxExit next mid v)/(CxExit h mid v)/' HzTraceRead
mutate sorttrace-tag '/^(thm HzTraceRead$/,$s/(use z path tag)/(use z path level)/' HzTraceRead
mutate registersort-trace '/^(thm HzRegister$/,/^(def HzStart /s/heads r b W stride trace p/heads r a W stride trace p/' HzRegister
mutate registersort-bucket '/^(def HzCall /,/^(thm HzRegister$/s/r (heads r)/r (heads W)/' HzRegister
mutate registersort-store '/^(def HzCall /,/^(thm HzRegister$/s/cap max a B/cap max b B/' HzRegister
mutate registersort-size '/^(thm HzAdapt$/,/^(thm HzSound$/s/lit T X n c W B next fixed observed/lit T X c n W B next fixed observed/' HzAdapt
mutate registersort-term '/^(thm HzAdapt$/,/^(thm HzSound$/s/keep op out S init A/keep op out S S A/' HzAdapt
mutate registersort-map '/^(thm HzSound$/,$s/(pair old trail/(pair boot trail/' HzSound
mutate registersort-commands '/^(thm HzSound$/,/^  (fn th /s/L init F U G/L init G U F/' HzSound
mutate headforward-room '/^(thm HzAdd$/,/^  (fn max /s/(BiLt z len)/(BiLt a len)/' HzAdd
mutate headforward-debit '/^(thm HzEnter$/,/^  (fn inj /s/(PdPlus mid Pk1 b)/(PdPlus mid Pk2 b)/' HzEnter
mutate headforward-fuel '/^(thm HzEnter$/,/^  (fn inj /s/(CxOk body h mid ok)/(CxOk body h b ok)/' HzEnter
mutate headforward-loose '/^(thm HzEnter$/,/^  (fn inj /s/(HzRoom max len a Pk3/(HzRoom max len a Pk1/' HzEnter
mutate headforward-payload '/^(thm HzReturn$/,/^  (fn word /s/(ok h b (h (ptr (BiS (idx z)))))/(ok h b (h (ptr (idx z))))/' HzReturn
mutate headforward-sort '/^(thm HzReturn$/,/^  (fn word /s/(McWordEq (h (ptr (idx z))) (word Pk1))/(McWordEq (h (ptr (idx z))) (word BiZ))/' HzReturn
mutate headforward-first '/^(thm HzReturn$/,/^  (fn word /s/(HzRoom max len (idx z) Pk1/(HzRoom max len (idx z) Pk3/' HzReturn
mutate headforward-value '/^(thm HzReload$/,/^  (fn ptr /s/(ok h b saved)/(ok h b McZero)/' HzReload
mutate headforward-offset '/^(thm HzReload$/,/^(thm HzSave$/s/(HzAdd max len a Pk5 p load h b ok room5/(HzAdd max len a Pk4 p load h b ok room5/' HzReload
mutate headforward-save '/^(thm HzSave$/,/^(thm HzBranch$/s/(CxSet pick ptr i t (CxSome t))/(CxSet pick ptr i McZero (CxSome t))/' HzSave
mutate headforward-second '/^(thm HzBranch$/,$s/(readS k x) h b ok room2/(readS k x) h b ok room1/' HzBranch
mutate headforward-app '/^(thm HzBranch$/,$s/(tag Pk10) app write h b ok noApp/(tag Pk10) app write h b ok noLet/' HzBranch
mutate headcompute-cap '/^(thm HzOffsets$/,/^(thm HzInvoke$/s/(checked Pk5 (FxFive a) (BiS room)/(checked Pk5 (FxFive a) room/' HzOffsets
mutate headcompute-order '/^(thm HzOffsets$/,/^(thm HzInvoke$/s/live3 bound3 fits3/live2 bound3 fits3/' HzOffsets
mutate headcompute-saved '/^(thm HzInvoke$/,/^  (fn inj /s/(post h n (h q))/(post h n t)/' HzInvoke
mutate headcompute-cold '/^(thm HzInvoke$/,/^  (fn inj /s/(post (CxPut pick h q t) n t)/(post h n t)/' HzInvoke
mutate headcompute-after '/^(thm HzAfter$/,/^  (fn inj /s/(next (ptr (FgThird a)))/(next (ptr q))/' HzAfter
mutate headcompute-first '/^(thm HzTwice$/,/^  (fn inj /s/(CxExit next (BiS n) v)/(CxExit h (BiS n) v)/' HzTwice
mutate headcompute-next '/^(thm HzTwice$/,/^  (fn inj /s/(CxOk cmd next (BiS n)/(CxOk cmd h (BiS n)/' HzTwice
mutate headcompute-level '/^(thm HzTwice$/,/^  (fn inj /s/(CxExit next n v)/(CxExit next n t)/' HzTwice
mutate headcompute-payload '/^(thm HzReduced$/,$s/payload (McWordEq (raw U (BiS (idx z))) v)/payload (McWordEq (raw S (BiS (idx z))) v)/' HzReduced
mutate headcompute-cut '/^(thm HzReduced$/,$s/(reduce (KSort (levels w)))/(reduce (KSort (levels v)))/' HzReduced
mutate headcompute-term '/^(thm HzReduced$/,$s/MmReduced D KNil d S U t z/MmReduced D KNil d S U z z/' HzReduced
mutate sorttyped-heap '/^(thm HzTyped$/,/^  (fn th /s/(MmInfer D KNil d x T t S)/(MmInfer D KNil d x T t U)/' HzTyped
mutate sorttyped-level '/^(thm HzTyped$/,/^  (fn th /s/(KsMember H (d T x) (KSort (levels v)))/(KsMember H (d T x) (KSort (levels t)))/' HzTyped
mutate sorttyped-blank '/^(thm HzSeed$/,/^  (fn inj /s/(h (ptr (FxFive a)))/(h (ptr (FsSix a)))/' HzSeed
mutate sorttyped-size '/^(thm HzFit$/,/^(thm HzDecode$/s/(FaColumn at n (idx t) Pk6/(FaColumn at n (idx t) Pk5/' HzFit
mutate sorttyped-range '/^(thm HzFit$/,/^(thm HzDecode$/s/(JfEarlier at IaEight n Pk6 N BiZ/(JfEarlier at IaEight n Pk6 n BiZ/' HzFit
mutate sorttyped-code '/^(thm HzDecode$/,/^(thm HzComputed$/s/(arena h) (arena next)/(arena h) (arena h)/' HzDecode
mutate sorttyped-key '/^(thm HzDecode$/,/^(thm HzComputed$/s/tag first second (RwId McZero)/tag first link (RwId McZero)/' HzDecode
mutate sorttyped-decoder '/^(thm HzComputed$/,$s/plain links decode codes/plain links read codes/' HzComputed
mutate sorttyped-last '/^(thm HzComputed$/,$s/(left cold warm runs)/(right cold warm runs)/' HzComputed
mutate sorttyped-value '/^(thm HzComputed$/,/^  (fn th /s/(let v (h (ptr (BiS a)))/(let v (h (ptr a))/' HzComputed
mutate letpath-sub '/^(thm JzZeta$/,/^  (fn D /s/(KSub y x)/(KSub x y)/' JzZeta
mutate letpath-bind '/^(thm JzZeta$/,/^  (fn D /s/(KLet x y)/(KLet y x)/' JzZeta
mutate letpath-start '/^(thm JzCarry$/,/^  (fn D /s/(MmPath D KNil d S U)/(MmPath D KNil d U S)/' JzCarry
mutate letpath-final '/^(thm JzCarry$/,/^  (fn D /s/(MmHead D KNil d t S v V)/(MmHead D KNil d t S v U)/' JzCarry
mutate letpath-direction '/^(thm JzPublish$/,/^  (fn D /s/(MrReduce D KNil (d S t) (d S v))/(MrReduce D KNil (d S v) (d S t))/' JzPublish
mutate letpath-cache '/^(thm JzPublish$/,/^  (fn D /s/(McOne McW t v)/(McOne McI t v)/' JzPublish
mutate letpath-ready '/^(thm JzPublish$/,/^  (fn D /s/(MmReach D KNil d S)/(MmReach D KNil d U)/' JzPublish
mutate letpath-source '/^(thm JzFinish$/,/^  (fn D /s/(KLet (d S x) (d S y))/(KLet (d S x) (d U y))/' JzFinish
mutate letpath-call '/^(thm JzFinish$/,/^  (fn D /s/(MmHead D KNil d z U v V)/(MmHead D KNil d t U v V)/' JzFinish
mutate letpath-publish '/^(thm JzFinish$/,/^  (fn D /s/(McEdit V W (McOne McW t v))/(McEdit V W (McOne McW t t))/' JzFinish
mutate letstore-row '/^(def JzRow /,/^(thm JzCell$/s/(McWordEq (b Rw5) v)/(McWordEq (b Rw5) t)/' JzCell
mutate letstore-label '/^(def JzRow /,/^(thm JzCell$/s/(McWordEq x t)/(McWordEq x v)/' JzCell
mutate letstore-delta '/^(def JzDelta /,/^(thm JzRows$/s/(McOne McW t v/(McOne McW v t/' JzRows
mutate letstore-type '/^(def JzDelta /,/^(thm JzRows$/s/(McTypeAt U x)/(McHeadAt U x)/' JzRows
mutate letstore-position '/^(thm JzStore$/,/^  (fn inj /s/(FxFive (idx t)) v G/(FxFive (idx v)) v G/' JzStore
mutate letstore-flag '/^(thm JzStore$/,/^  (fn inj /s/(raw U (FxFive (idx t)))/(raw S (FxFive (idx t)))/' JzStore
mutate letstore-edit '/^(thm JzEdit$/,/^  (fn inj /s/(McEdit S U (McOne McW t v))/(McEdit S U (McOne McW t t))/' JzEdit
mutate letstore-link '/^(thm JzEdit$/,/^  (fn inj /s/(RwLinks m Rw7 S)/(RwLinks m Rw7 U)/' JzEdit
mutate letstore-body '/^(def JzFields /,/^(thm JzFetched$/s/(use k x)/(fn y MsWord (use k x x))/' JzFetched
mutate letstore-arg '/^(def JzFields /,/^(thm JzFetched$/s/(use k x)/(use x k)/' JzFetched
mutate letstore-offset '/^(def JzFields /,/^(thm JzFetched$/s/(CxAdd max a Pk2/(CxAdd max a Pk1/' JzFetched
mutate letcode-arg '/^(def JxLet /,/^(def JzLoose /s/max replace y x/max replace x y/' JzCode
mutate letcode-depth '/^(def JxLet /,/^(def JzLoose /s/(rec z j)/(rec z depth)/' JzCode
mutate letcode-frame '/^(def JxLet /,/^(def JzLoose /s/(addr H) (len H)/(addr h) (len h)/' JzCode
mutate letcode-open '/^(def JxOpen /,/^(def JxLet /s/(replace y x JxStart/(replace x y JxStart/' JzCode
mutate letcode-body '/^(def JxOpen /,/^(def JxLet /s/(idx y) JxBody/(idx x) JxBody/' JzCode
mutate letcode-return '/^(def JxLet /,/^(def JzLoose /s/max (idx t) v H/max (idx t) z H/' JzCode
mutate letcode-put '/^(thm JzPost$/,/^  (fn inj /s/(CxPut pick h (ptr i) v)/(CxPut pick h (ptr i) t)/' JzPost
mutate letcode-layout '/^(thm JzPost$/,/^(thm JzOpened$/s/(EzLayout raw key flag word at N G U after)/(EzLayout raw key flag word at N F S before)/' JzPost
mutate letcode-edge '/^(thm JzPost$/,$s/(let update (McEdit S U (McOne McW t v))/(let update (McEdit S U (McOne McW v t))/' JzPost
mutate letopen-model '/^(thm MrOpenModel$/,/^(thm MrInvariant$/s/(MfOpenOk th inj sep keys h y x z open r)/(MfOpenOk th inj sep keys h x y z open r)/' MrOpenModel
mutate letopen-declare '/^(thm KxOpened$/,/^(thm KxRefine$/s/(trans g (KSub y x) z v/(trans g (KSub x y) z v/' KxOpened
mutate letopen-graph '/^(thm JzMatched$/,/^  (fn D /s/(MfGraphOpen y x z)/(MfGraphOpen x y z)/' JzMatched
mutate letopen-term '/^(thm JzFinish$/,/^  (fn D /s/(MfGraphOpen (d S y) (d S x) (d U z))/(MfGraphOpen (d S y) (d S x) (d S z))/' JzFinish
mutate letopen-run '/^(thm JzOpened$/,/^  (fn inj /s/(replace y x BiZ BiZ HmHeadLimit h b H n z)/(replace x y BiZ BiZ HmHeadLimit h b H n z)/' JzOpened
mutate letopen-budget '/^(thm JzOpened$/,/^  (fn inj /s/(ok H n z)/(ok h b z)/' JzOpened
mutate letopen-bound '/^(thm JzOpened$/,/^  (fn inj /s/(Not (BiLt Pk1 (idx (h /(Not (BiLt BiZ (idx (h /' JzOpened
mutate letopen-frame '/^(thm JzResumed$/,$s/(addr G) (len G) max (idx t) v G k ok store/(addr H) (len G) max (idx t) v G k ok store/' JzResumed
mutate letopen-result '/^(thm JzResumed$/,$s/(give G k v returned/(give G n v returned/' JzResumed
mutate letopen-depth '/^(thm JzResumed$/,/^  (fn inj /s/(rec z (BiS depth) H n G k v)/(rec z depth H n G k v)/' JzResumed
mutate letframe-slot '/^(thm JzCached$/,/^  (fn /s/(let i (FxFive (idx t))/(let i (idx t)/' JzCached
mutate letframe-return '/^(thm JzCached$/,/^  (fn /s/(MmHead D KNil d t S (h (ptr i)) S)/(MmHead D KNil d t S t S)/' JzCached
mutate letframe-empty '/^(thm JzCached$/,/^  (fn /s/(Not (McWordEq (h (ptr i)) McZero))/(McWordEq (h (ptr i)) McZero)/' JzCached
mutate letframe-tag '/^(thm JzLetCode$/,/^  (fn /s/(PnCode key (word BpLet) KLet)/(PnCode key (word BpLam) KLet)/' JzLetCode
mutate letframe-order '/^(thm JzUnpack$/,$s/(code (F i) (F j) d S P/(code (F j) (F i) d S P/' JzUnpack
mutate letframe-field '/^(thm JzUnpack$/,$s/(observed j pre b2/(observed i pre b1/' JzUnpack
mutate letframe-path '/^(thm JzMove$/,/^  (fn /s/(MmPath D KNil d (view h) (view G))/(MmPath D KNil d (view G) (view h))/' JzMove
mutate letframe-live '/^(thm JzMove$/,/^  (fn /s/(JzIn D d view safe G t)/(JzIn D d view safe G McZero)/' JzMove
mutate letframe-decode '/^(thm JzRead$/,/^  (fn /s/(McDecode d S)/(McStable d S)/' JzRead
mutate letframe-post '/^(thm JzStoreOk$/,$s/pre post base mux live bound/pre pre base mux live bound/' JzStoreOk
mutate letframe-room '/^(thm JzStoreOk$/,$s/room h t v valid/room h t t valid/' JzStoreOk
mutate letframe-store '/^(thm JzStoreOk$/,$s/ptr view pick h t v$/ptr view pick h v t/' JzStoreOk
mutate letframe-self '/^(thm JzDirect$/,$s/(FxSelf D d S t U dec live edit)/(FxSelf D d S t S dec live edit)/' JzDirect
mutate letframe-depth '/^(thm JzGrow$/,/^  (fn /s/(step (JzTree step))/(JzTree step)/' JzGrow
mutate letframe-induct '/^(thm JzInduct$/,$s/(JzOut D d view safe before x after y)/(JzOut D d view safe before x before y)/' JzInduct
mutate letframe-child '/^(thm JzInduct$/,/^  (fn /s/(JzValid D d view safe (step rec))/(JzValid D d view safe rec)/' JzInduct
mutate letframe-split '/^(thm JzJoin$/,/^  (fn /s/(view H)/(view G)/' JzJoin
mutate letframe-value '/^(thm JzJoin$/,/^  (fn /s/(FxFive (idx t))) v) v/(FxFive (idx t))) t) v/' JzJoin
mutate letframe-newbase '/^(thm JzJoin$/,/^  (fn /s/(addr G (FxFive/(addr h (FxFive/' JzJoin
mutate lettree-depth '/^(def JxHead /,/^(def JzStep /s/(BiLt HxLimit depth)/(BiLt HxLimit BiZ)/' JzHeadCode
mutate lettree-heap '/^(def JzStep /,/^(thm JzHeadCode$/s/(CxExit G n v)/(CxExit h n v)/' JzHeadCode
mutate lettree-order '/^(def JzBranch /,/^(def JxHead /s/rec t depth x y)/rec t depth y x)/' JzHeadCode
mutate lettree-app '/^(def JzBranch /,/^(def JxHead /s/(word HxApp)/(word HxLet)/' JzHeadCode
mutate lettree-sub '/^(thm JzLetRun$/,$s/sub h t b H n z input/sub h t n H b z input/' JzLetRun
mutate lettree-budget '/^(thm JzLetRun$/,$s/valid z (BiS depth) H n G k v/valid z (BiS depth) H b G k v/' JzLetRun
mutate lettree-slot '/^(thm JzLetRun$/,$s/(addr G (FxFive (idx t))) v/(addr h (FxFive (idx t))) v/' JzLetRun
mutate lettree-store '/^(thm JzMiss$/,$s/(CxPut pick h (ptr (FxFive a)) t)/(CxPut pick h (ptr a) t)/' JzMiss
mutate lettree-tag '/^(thm JzMiss$/,$s/(word Pk11)) bind rest/(word Pk10)) bind rest/' JzMiss
mutate lettree-reach '/^(thm JzResult$/,$s/(FxAfter D d S t v U start head)/start/' JzResult
mutate lettree-denote '/^(thm JzResult$/,/^  (fn /s/(KxEqual D KNil (d S t) (d U v))/(KxEqual D KNil (d S t) (d S v))/' JzResult
mutate lettree-base '/^(thm JzResult$/,/^  (fn /s/(KConstants (KDen L) (KStack L) D)/(KConstants (KDen L) (KStack L) (fn x KT a KT False))/' JzResult
mutate lettree-cold '/^(thm JzAdvance$/,$s/rec h t depth mid ok/rec h t depth b ok/' JzAdvance
mutate lettree-warm '/^(thm JzAdvance$/,$s/(MmHead D KNil d t S saved S)/(MmHead D KNil d t S t S)/' JzAdvance
mutate lettree-child '/^(thm JzAdvance$/,/^  (fn /s/(JzValid D d view safe rec)/(JzValid D d view safe (JzStep word idx addr len max pick replace rec))/' JzAdvance
mutate lettree-output '/^(thm JzSound$/,/^  (fn /s/(MmReach D KNil d (view G))/(MmReach D KNil d (view h))/' JzSound
mutate lettree-result '/^(thm JzSound$/,/^  (fn /s/(d (view G) v)/(d (view G) t)/' JzSound
mutate lettree-tree '/^(thm JzSound$/,/^  (fn /s/(JzTree step t depth h b G n v)/(JzTree step t depth h n G b v)/' JzSound
mutate replace-mode '/^(thm KzGrow$/,$s/(KzTree step body arg i mode limit/(KzTree step body arg i limit mode/' KzGrow
mutate replace-induct '/^(thm KzInduct$/,/^  (fn /s/(KzSubset (step rec) P)/(KzSubset rec P)/' KzInduct
mutate replace-row '/^(thm KzSkip$/,$s/(skip d t l f row/(skip d t f l row/' KzSkip
mutate replace-hit '/^(thm KzHit$/,$s/(bound d i a (BiSym/(bound d i (BiB i) (BiSym/' KzHit
mutate replace-miss '/^(thm KzMiss$/,$s/(BiMiss BiB d a i ne)/(BiMiss BiB i a i ne)/' KzMiss
mutate replace-fork '/^(thm KzFork$/,$s/second (BiRunOpen a (s d) y v)/second (BiRunOpen a d y v)/' KzFork
mutate replace-atom '/^(thm KzAtom$/,$s/(atom d c)/(atom BiZ c)/' KzAtom
mutate replace-local '/^(thm KzLocal$/,$s/(local d i (BiV i)/(local d i (BiB i)/' KzLocal
mutate replace-join '/^(thm KzCompose$/,/^  (fn /s/(KzLink D d view safe tree H G)/(KzLink D d view safe tree h G)/' KzCompose
mutate replace-keep '/^(thm KzKeep$/,/^  (fn /s/(BiSame (tree h t) (tree H t))/(BiSame (tree H t) (tree h t))/' KzKeep
mutate replace-ready '/^(thm KzReady$/,/^  (fn /s/(safe H)/(safe h)/' KzReady
mutate replace-limit '/^(thm KzLimit$/,/^  (fn /s/(Not (BiLt Pk1 i))/(Not (BiLt i Pk1))/' KzLimit
mutate replace-zero '/^(thm KzZero$/,/^  (fn /s/(BiEq (idx x) BiZ)/(BiEq (idx x) Pk1)/' KzZero
mutate replace-depth '/^(thm KzDepth$/,/^  (fn /s/(BiNat (s i))/(BiNat BiZ)/' KzDepth
mutate replace-bound '/^(thm KzSub$/,$s/(KzLimit inj sep l nat limit)/(KzLimit inj sep i natural limit)/' KzSub
mutate replace-argument '/^(thm KzSub$/,$s/(valid y x BiZ BiZ HmHeadLimit/(valid x y BiZ BiZ HmHeadLimit/' KzSub
mutate replace-quote '/^(thm KzSub$/,$s/(quote H z after sz)/(quote h z ready sz)/' KzSub
mutate replace-match '/^(thm KzBound$/,$s/(KzHit a i (idx x)/(KzHit a i i/' KzBound
mutate replace-plain '/^(thm KzPlain$/,$s/(KzMiss a i (idx x)/(KzMiss a (idx x) (idx x)/' KzPlain
mutate replace-reuse '/^(thm KzReused$/,/^  (fn /s/(KzReuse x y u v)/(KzReuse x y v u)/' KzReused
mutate replace-pair '/^(thm KzReused$/,/^  (fn /s/(tree G u) (tree G v)/(tree G u) (tree G u)/' KzReused
mutate replace-exit '/^(thm KzExit$/,/^  (fn /s/(CxExit H n z h m u)/(CxExit H n z h m t)/' KzExit
mutate openrun-depth '/^(thm KzChildren$/,/^  (fn /s/(rec y a (s i) c g U r G m v)/(rec y a i c g U r G m v)/' KzChildren
mutate openrun-heap '/^(thm KzChildren$/,/^  (fn /s/(rec y a (s i) c g U r G m v)/(rec y a (s i) c g h r G m v)/' KzChildren
mutate openrun-budget '/^(thm KzChildren$/,/^  (fn /s/(rec y a (s i) c g U r G m v)/(rec y a (s i) c g U b G m v)/' KzChildren
mutate openrun-result '/^(thm KzChildren$/,/^  (fn /s/(tree G u) (tree G v)/(tree U u) (tree G v)/' KzChildren
mutate openrun-keep '/^(thm KzReturn$/,$s/(finish G t link/(finish G u link/' KzReturn
mutate openrun-node '/^(thm KzReturn$/,$s/(alloc k s u v G m H n z/(alloc k s v u G m H n z/' KzReturn
mutate openrun-compose '/^(thm KzReturn$/,$s/(KzCompose D d view safe tree h G H link step)/(KzCompose D d view safe tree h G H step link)/' KzReturn
mutate openrun-offset '/^(thm KzAdvance$/,$s/(FgSumThree inj sep j q sum/(FgSumThree inj sep i q sum/' KzAdvance
mutate openrun-parent '/^(thm KzAdvance$/,$s/sx sy parent l rcall/sx sy parent rcall l/' KzAdvance
mutate openrun-hit '/^(thm KzAdvance$/,$s/(finish mid a ready arg/(finish mid t ready arg/' KzAdvance
mutate openrun-recurse '/^(thm KzAdvance$/,/^  (fn /s/(KzSubset rec (KzSpec D d view safe tree))/(KzSubset rec (RzStep word idx addr len node rec))/' KzAdvance
mutate openrun-call '/^(thm KzOpens$/,$s/(KzSub inj sep D d view safe tree word idx addr len/(KzSub inj sep D d view safe tree word idx addr (fn h RwAddr BiZ)/' KzOpens
mutate openrun-source '/^(thm KzSound$/,/^  (fn /s/(d (view h) t)/(d (view G) t)/' KzSound
mutate openrun-semantics '/^(thm KzSound$/,/^  (fn /s/(MrE L KNil (d (view h) t) (d (view G) v))/(MrE L KNil (d (view h) t) (d (view h) v))/' KzSound
mutate openrun-trace '/^(thm KzSound$/,/^  (fn /s/(JzTree step t depth h b G n v)/(JzTree step t depth G b h n v)/' KzSound
mutate openrun-model '/^(thm KzSound$/,/^  (fn /s/(KConstants (KDen L) (KStack L) D)/(KConstants (KDen L) (KStack L) (fn x KT a KT False))/' KzSound
mutate openrun-left '/^(def KzProgram /,/^(def RzStep /s/(rec x a i close f h mid U r u)/(rec y a i close f h mid U r u)/' KzAdvance
mutate openrun-right '/^(def KzProgram /,/^(def RzStep /s/(rec y a (s i) close g U r G m v)/(rec y a (s i) close g h mid G m v)/' KzAdvance
mutate openrun-allocate '/^(def KzProgram /,/^(def RzStep /s/(node k u v G m H n z)/(node k u v h mid H n z)/' KzAdvance
mutate openrun-reuse '/^(def KzProgram /,/^(def RzStep /s/(exit G m t)/(exit G m u)/' KzAdvance
mutate openrun-example '/^(thm KzExample$/,/^  (fn /s/HmHeadLimit h (BiS n) h n a/HmHeadLimit h (BiS n) h n t/' KzExample
mutate openrun-debit '/^(thm KzExample$/,/^  (fn /s/HmHeadLimit h (BiS n) h n a/HmHeadLimit h (BiS n) h (BiS n) a/' KzExample
mutate openrun-prune '/^(thm KzExample$/,/^  (fn /s/(BiEq (idx (F (FgThird j))) Pk1)/(BiEq (idx (F (FgThird j))) BiZ)/' KzExample
mutate closecode-prune '/^(thm LzSkip$/,/^  (fn /s/(BiLt f z)/(BiLe f z)/' LzSkip
mutate closecode-bound '/^(thm LzHit$/,$s/(BiHit BiV z (BiB d))/(BiHit BiV z (BiB z))/' LzHit
mutate closecode-retain '/^(thm LzMiss$/,$s/(BiMiss BiV z (BiB d) i ne)/(BiMiss BiV d (BiB d) i ne)/' LzMiss
mutate closecode-fork '/^(thm LzFork$/,$s/second (BiRunClose z (s d) y v)/second (BiRunClose z d y v)/' LzFork
mutate closecode-atom '/^(thm LzAtom$/,$s/(atom d c)/(atom z c)/' LzAtom
mutate closecode-index '/^(thm LzIndex$/,$s/(bound d i (BiB i)/(bound d i (BiB d)/' LzIndex
mutate closecode-serial '/^(thm LzGraph$/,/^  (fn /s/(BiRunClose z BiZ t u)/(BiRunClose BiZ z t u)/' LzGraph
mutate closecode-quote '/^(thm LzGraph$/,/^  (fn /s/(BqQuote p a g u closed)/(BqQuote p a g t closed)/' LzGraph
mutate closecode-env '/^(thm LzMeaning$/,/^  (fn /s/(VPair r (g z))/(VPair (g z) r)/' LzMeaning
mutate closecode-slot '/^(thm LzOffset$/,/^  (fn /s/(BiS (FgThird j))/(FgThird j)/' LzOffset
mutate closecode-leaf '/^(thm LzPlain$/,$s/(LzMiss z i j/(LzMiss z j j/' LzPlain
mutate closecode-keep '/^(thm LzPlain$/,/^  (fn /s/(Not (BiSame (BiV z) term))/(Not (BiSame (BiV i) term))/' LzPlain
mutate closecode-state '/^(thm LzExit$/,/^  (fn /s/(CxExit H n z h m t)/(CxExit H n z H m t)/' LzExit
mutate closecode-call '/^(thm LzCode$/,/^  (fn /s/(node (word Pk8) x z H n G m v)/(node (word Pk8) z x H n G m v)/' LzCode
mutate closecode-mode '/^(thm LzCode$/,/^  (fn /s/t a BiZ Pk1 HmHeadLimit/t a BiZ BiZ HmHeadLimit/' LzCode
mutate closecode-source '/^(thm LzCode$/,/^  (fn /s/HmHeadLimit h b H n z/HmHeadLimit h b H n t/' LzCode
mutate closepath-hit '/^(thm LzFound$/,/^  (fn /s/(McWordEq t a)/(McWordEq t z)/' LzFound
mutate closepath-depth '/^(thm LzChildren$/,$s/(valid y a (s i)/(valid y a i/' LzChildren
mutate closepath-serial '/^(thm LzChildren$/,$s/runY serial/runY i/' LzChildren
mutate closepath-order '/^(thm LzChildren$/,$s/(tree G u) (tree G v) left right/(tree G v) (tree G u) left right/' LzChildren
mutate closepath-reuse '/^(thm LzReturn$/,$s/(finish G t link/(finish G u link/' LzReturn
mutate closepath-alloc '/^(thm LzReturn$/,$s/(alloc k s u v G m H n z/(alloc k s v u G m H n z/' LzReturn
mutate closepath-newest '/^(thm LzAdvance$/,$s/(LzOffset inj sep j q sum/(LzOffset inj sep i q sum/' LzAdvance
mutate closepath-body '/^(thm LzAdvance$/,$s/sx sy parent l rcall/sx sy parent rcall l/' LzAdvance
mutate closepath-exmode '/^(thm LzExample$/,$s/KzGrow step a a BiZ Pk1/KzGrow step a a BiZ BiZ/' LzExample
mutate closepath-exdebit '/^(thm LzExample$/,$s/(give n q (BiRefl Pk1)/(give (BiS n) q (BiRefl Pk1)/' LzExample
mutate closepath-exbound '/^(thm LzExample$/,$s/(give (word BiZ) fits made)/(give (word Pk1) fits made)/' LzExample
mutate closepath-close '/^(thm LzInfer$/,/^  (fn /s/(MlAbstract t MlGraphClose b)/(MlAbstract t MlGraphClose a)/' LzInfer
mutate closepath-model '/^(thm LzType$/,/^  (fn /s/(KsMember h (KLam a u) z)/(KsMember h (KLam a u) a)/' LzType
mutate closepath-zero '/^(thm LzQuoted$/,$s/(KzZero word idx (F i)/(KzZero word idx (F (BiS i))/' LzQuoted
mutate closepath-env '/^(thm LzQuoted$/,$s/(LzGraph p f a g serial/(LzGraph p f a g BiZ/' LzQuoted
mutate closepath-tail '/^(thm LzTail$/,/^  (fn /s/(node (word Pk8) x z H n G m v)/(node (word Pk8) z x H n G m v)/' LzTail
mutate closepath-decode '/^(thm LzProductRead$/,$s/(advance y reach path/(advance x reach path/' LzProductRead
mutate closepath-allocation '/^(thm LzProductRead$/,$s/(code x y (P target)/(code y x (P target)/' LzProductRead
mutate closepath-decoder '/^(thm LzTransport$/,/^  (fn /s/(MlGraphClose v (d (view h) t) (d (view H) z))/(MlGraphClose v (d (view h) t) (e (view H) z))/' LzTransport
mutate closepath-domain '/^(thm LzPi$/,/^  (fn /s/(d (view h) x)/(d (view H) x)/' LzPi
mutate closepath-output '/^(thm LzSound$/,/^  (fn /s/(let result (d (view G) v)/(let result (d (view h) v)/' LzSound
mutate closepath-reach '/^(thm LzSound$/,/^  (fn /s/(And (MmReach D KNil d (view G))/(And (MmReach D KNil d (view h))/' LzSound
mutate closepath-round '/^(thm LzRound$/,$s/(BiRev (BiV serial) (tree H a)/(BiRev (BiV serial) (tree h a)/' LzRound
mutate closepath-argument '/^(thm LzUndo$/,/^  (fn /s/z a BiZ BiZ HmHeadLimit H n G m u/z t BiZ BiZ HmHeadLimit H n G m u/' LzUndo
mutate closepath-tree '/^(thm LzUndo$/,/^  (fn /s/(BiSame (tree h t) (tree G u))/(BiSame (tree h t) (tree G z))/' LzUndo
mutate closepath-dependent '/^(def LzBody /,/^(thm LzEach$/s/(BsEq (d (view H) z) b)/(BsEq (d (view h) t) b)/' LzEach
mutate quoteeq-index '/^(thm MzIndex$/,$s/(same w below/(same v below/' MzIndex
mutate quoteeq-indexlift '/^(thm MzIndex$/,$s/(top (BsEq (KUp u))/(top (BsEq u)/' MzIndex
mutate quoteeq-app '/^(thm MzJoin$/,$s/(join KApp/(join (p k)/' MzJoin
mutate quoteeq-bind '/^(thm MzJoin$/,$s/(join (p k)/(join KApp/' MzJoin
mutate quoteeq-order '/^(thm MzJoin$/,$s/(BsEq (F x y) (F u t))/(BsEq (F x y) (F t u))/' MzJoin
mutate quoteeq-atom '/^(thm MzAtom$/,$s/BqAtomOut keys p a j c y/BqAtomOut keys p a g c y/' MzAtom
mutate quoteeq-value '/^(thm MzVar$/,$s/VSym (g i) (j i)/VSym (j i) (g i)/' MzVar
mutate quoteeq-right '/^(thm MzFork$/,$s/rightIH y s qy qs/rightIH y r qy qs/' MzFork
mutate quoteeq-fork '/^(thm MzFork$/,$s/MzJoin p k b x y r s/MzJoin p k b x y s r/' MzFork
mutate quoteeq-bound '/^(thm MzBound$/,$s/MzIndex inj sep i x y/MzIndex inj sep i y x/' MzBound
mutate quoteeq-hit '/^(thm MzExact$/,$s/(key agree (bound depth))/(key agree (bound i))/' MzExact
mutate quoteeq-miss '/^(thm MzExact$/,$s/(same i miss)/(same r miss)/' MzExact
mutate quoteeq-recurse '/^(thm MzExact$/,$s/(MzFork keys p a g j k s l q)/(MzFork keys p a g j k s q l)/' MzExact
mutate quoteeq-result '/^(thm MzClosed$/,/^  (fn /s/(MzAgree p a g j u)/(MzAgree p a g j t)/' MzClosed
mutate quoteeq-earlier '/^(thm MzOlder$/,/^  (fn /s/(BiLt b r)/(BiLt l r)/' MzOlder
mutate quoteeq-row '/^(thm MzOpen$/,$s/(local serial nat)/(local BiZ nat)/' MzOpen
mutate quoteeq-local '/^(thm MzOpen$/,$s/(local serial))))/(local BiZ))))/' MzOpen
mutate quoteeq-resultopen '/^(thm MzOpen$/,$s/use p f atoms g t l b a serial u/use p f atoms g t l b a serial t/' MzOpen
mutate quoteeq-call '/^(thm MzCalls$/,$s/(call I W C Q rules local)/(call I W C Q rules)/' MzCalls
mutate quoteeq-typed '/^(thm MzLocal$/,$s/(name (fn term KT (I KNil term A)) local)/(name (fn term KT (I KNil term y)) local)/' MzLocal
mutate quoteeq-lift '/^(thm MzLift$/,$s/(infer I W C Q rules)/(infer I W C Q local)/' MzLift
mutate valuations-selected '/^(thm MzValuation$/,$s/(use p f atoms j tags fits value quote)/(use p f atoms j tags fits (VRefl v) quote)/' MzValuation
mutate valuations-origin '/^(thm MzAcross$/,/^  (fn /s/(d (view B) y) (d (view H) z)/(d (view J) y) (d (view H) z)/' MzAcross
mutate valuations-older '/^(thm MzAcross$/,/^  (fn /s/(BiLt b serial)/(BiLt l serial)/' MzAcross
mutate valuations-family '/^(thm MzAcross$/,/^  (fn /s/(MzFamily D A view safe tree p atoms g serial J w h t)/(MzFamily D A view safe tree p atoms g serial J t h w)/' MzAcross
mutate valuations-same '/^(thm MzAcross$/,$s/MzOlder inj sep keys p atoms j g serial/MzOlder inj sep keys p atoms g j serial/' MzAcross
mutate valuations-letter '/^(thm MzAcross$/,$s/(e (view J) w) tags row/(e (view J) y) tags row/' MzAcross
mutate valuations-pass '/^(thm MzAcross$/,$s/(quote J w sj sw)/(quote B w sj sw)/' MzAcross
mutate valuations-returned '/^(thm MzAcross$/,$s/MzClosed inj sep keys p atoms j g serial BiZ (tree h t) (tree H z)/MzClosed inj sep keys p atoms j g serial BiZ (tree H z) (tree h t)/' MzAcross
mutate valuations-codomain '/^(thm MzAcross$/,$s/(read H z sh sz)/(read h t sh sz)/' MzAcross
mutate valuations-loose '/^(thm MzDomain$/,$s/(KzZero word idx (F i) fits zero/(KzZero word idx (F (BiS i)) fits zero/' MzDomain
mutate valuations-domain '/^(thm MzDomain$/,$s/(rows B x ready seen)/(rows B x ready seen (BiRefl BiZ))/' MzDomain
mutate valuations-sort '/^(thm MzSound$/,/^  (fn /s/(MrReduce D KNil) A i)/(MrReduce D KNil) u i)/' MzSound
mutate valuations-open '/^(thm MzSound$/,$s/(valid y a BiZ BiZ HmHeadLimit/(valid a y BiZ BiZ HmHeadLimit/' MzSound
mutate valuations-link '/^(thm MzSound$/,$s/B J h begin child/B J h child begin/' MzSound
mutate valuations-local '/^(thm MzSound$/,$s/BiChain (BiV serial) (tree B a) (tree h a)/BiChain (BiV serial) (tree B x) (tree h a)/' MzSound
mutate valuations-inferred '/^(thm MzSound$/,$s/(MzCalls D A)/(MzCalls D u)/' MzSound
mutate valuations-stored '/^(thm MzSound$/,$s/(McReverse A (d T x) same goal/(McReverse A (d S x) same goal/' MzSound
mutate valuations-fresh '/^(thm MzSound$/,$s/(rows B y ready sy)/(rows B x ready sx)/' MzSound
mutate valuations-input '/^(thm MzSound$/,$s/opened family/opened (family (g serial))/' MzSound
mutate valuations-close '/^(thm MzSound$/,$s/alloc t a BiZ Pk1 HmHeadLimit h b H n z/alloc t a BiZ BiZ HmHeadLimit h b H n z/' MzSound
mutate valuations-world '/^(thm MzSound$/,/^  (fn /s/(let result (d (view G) v)/(let result (d (view h) v)/' MzSound
mutate valuations-result '/^(thm MzSound$/,/^  (fn /s/(KsMember L (KLam A u) result)/(KsMember L (KLam A u) A)/' MzSound
mutate localid-name '/^(thm MzName$/,$s/(BiRev (BiV serial) t name/(BiRev t (BiV serial) name/' MzName
mutate localid-body '/^(thm MzIdentity$/,$s/(quote B a ready arg)/(quote B x ready domain)/' MzIdentity
mutate localid-heap '/^(thm MzIdentity$/,$s/(KzReady D d view safe tree B h link)/ready/' MzIdentity
mutate localid-eq '/^(thm MzIdentity$/,$s/(McReverse Y A/(McReverse A Y/' MzIdentity
mutate localid-free '/^(thm MzSkip$/,/^  (fn /s/(BiLt (idx (F q)) (idx (F i)))/(BiLt (idx (F i)) (idx (F q)))/' MzSkip
mutate localid-charge '/^(thm MzSkip$/,$s/(give n q (BiRefl Pk1)/(give (BiS n) q (BiRefl Pk1)/' MzSkip
mutate localid-prune '/^(thm MzSkip$/,$s/(prune older (fn Q CxEnd start (Q h n t) start))/(prune older (fn Q CxEnd start (Q h n a) start))/' MzSkip
mutate localid-offset '/^(thm MzSkip$/,$s/(PdNext BiS j Pk3 (FgThird j)/(PdNext BiS j Pk2 (FgThird j)/' MzSkip
mutate localid-payload '/^(thm MzTop$/,/^  (fn /s/(BiEq (idx x) BiZ)/(BiEq (idx x) Pk1)/' MzTop
mutate localid-index '/^(thm MzTop$/,$s/(BqIdxOut keys p atoms g (idx x)/(BqIdxOut keys p atoms g (idx z)/' MzTop
mutate localid-decoded '/^(thm MzReturn$/,/^  (fn /s/(KPi (d (view B) x) (d (view B) x))/(KPi (d (view B) x) (d (view G) x))/' MzReturn
mutate localid-row '/^(thm MzReturn$/,$s/key node h x x n G m v/key node h x v n G m v/' MzReturn
mutate localid-field '/^(thm MzComputed$/,/^  (fn /s/(let x (F (BiS local))/(let x (F local)/' MzComputed
mutate localid-argument '/^(thm MzComputed$/,$s/node y a B r/node a y B r/' MzComputed
mutate localid-age '/^(thm MzComputed$/,$s/(idx (F q)) read envs/(idx (F (FgThird k))) read envs/' MzComputed
mutate localid-tail '/^(thm MzComputed$/,$s/(give h n x skip build)/(give h n a skip build)/' MzComputed
mutate localid-typed '/^(thm MzComputed$/,$s/(goal KTop (KPi A A))/(goal A (KPi A A))/' MzComputed
mutate localid-return '/^(thm MzComputed$/,$s/(McReverse (KPi A A) ty out/(McReverse ty (KPi A A) out/' MzComputed
mutate localid-world '/^(thm MzComputed$/,$s/B x y a (BiS r) B r a h x/B x y a (BiS r) h r a h x/' MzComputed
mutate localid-intro '/^(thm MzComputed$/,/^  (fn /s/(KsMember L (KLam A KTop) (KPi A A))/(KsMember L (KLam A KTop) A)/' MzComputed
mutate betacode-depth '/^(thm NzCode$/,/^  (fn /s/(CxAdd max depth Pk1/(CxAdd max depth Pk2/' NzCode
mutate betacode-argument '/^(thm NzCode$/,/^  (fn /s/(rec x j)/(rec y j)/' NzCode
mutate betacode-order '/^(thm NzBuild$/,$s/(build (d S (McL k)) (d S (McR k))/(build (d S (McR k)) (d S (McL k))/' NzBuild
mutate betacode-fields '/^(thm NzUnpack$/,$s/(code (F i) (F j))/(code (F j) (F i))/' NzUnpack
mutate betacode-bounds '/^(thm NzUnpack$/,$s/(observed j pre b2/(observed j pre b1/' NzUnpack
mutate betacode-tag '/^(thm NzUnpack$/,$s/(observed a pre b0)/(observed i pre b1)/' NzUnpack
mutate betacode-open '/^(thm NzOpen$/,$s/(valid y x BiZ BiZ/(valid x y BiZ BiZ/' NzOpen
mutate betacode-limit '/^(thm NzOpen$/,$s/(KzLimit inj sep l nat limit)/(KzLimit inj sep i natural limit)/' NzOpen
mutate betacode-source '/^(thm NzOpen$/,$s/(quote h y ready sy)/(quote h x ready sx)/' NzOpen
mutate betacode-heap '/^(thm NzOpen$/,$s/(quote H z (KzReady/(quote h z (KzReady/' NzOpen
mutate betacode-lambda '/^(thm NzBeta$/,/^  (fn /s/(MrReduce D KNil f (KLam a u))/(MrReduce D KNil f (KLam u a))/' NzBeta
mutate betacode-domain '/^(thm NzBeta$/,/^  (fn /s/(MrInf D KNil x a)/(MrInf D KNil x u)/' NzBeta
mutate betacode-substitute '/^(thm NzBeta$/,$s/(opened KNil u x z v open/(opened KNil x u z v open/' NzBeta
mutate betacode-reduce '/^(thm NzBeta$/,$s/(beta KNil f a u x v/(beta KNil f a u x z/' NzBeta
mutate betacode-store '/^(thm NzStore$/,$s/(JzCarry D d S t V v W live path/(JzCarry D d S t W v V live path/' NzStore
mutate betacode-cache '/^(thm NzStore$/,$s/(JzPublish D d V t v W reached src dst/(JzPublish D d V v t W reached src dst/' NzStore
mutate betacode-result '/^(thm NzStore$/,/^  (fn /s/(MrReduce D KNil (d (view h) t) (d (view G) v))/(MrReduce D KNil (d (view h) t) (d (view h) v))/' NzStore
mutate betacode-children '/^(thm NzKids$/,$s/(pair (seen x) (seen y) sx sy)/(pair (seen x) (seen y) sy sx)/' NzKids
mutate betacode-flat '/^(thm NzAppKids$/,$s/h t BiStay layout/h t BiS layout/' NzAppKids
mutate betacode-bind '/^(thm NzLamKids$/,$s/h t BiS layout/h t BiStay layout/' NzLamKids
mutate betacode-distinct '/^(thm NzLamKids$/,$s/(distinct (lam (fn z MsWord (McWordEq z (word Pk10))) app))/(distinct app)/' NzLamKids
mutate betacode-middle '/^(thm NzDecode$/,$s/BiTrans r (BiS r) size/BiTrans r r size/' NzDecode
mutate betacode-decode '/^(thm NzDecode$/,$s/code b0 b1 b2 found/code b0 b2 b1 found/' NzDecode
mutate betarun-inspect-lam '/^(thm NzInspected$/,$s/(give tagBound tag)/(give tagBound (RwId (word Pk9)))/' NzInspected
mutate betarun-inspect-row '/^(thm NzInspected$/,$s/(CxRead (addr F) (len F) q body/(CxRead (addr F) (len F) a body/' NzInspected
mutate betarun-call-input '/^(thm NzInvoke$/,$s/t depth x y h b ok run/t depth y x h b ok run/' NzInvoke
mutate betarun-call-output '/^(thm NzInvoke$/,$s/(give F k f returned)/(give h k f returned)/' NzInvoke
mutate betarun-memo-field '/^(def NzProbe /,/^(thm NzUncached$/s/CxAdd max a HxCheck/CxAdd max a Pk2/' NzUncached
mutate betarun-memo-zero '/^(def NzProbe /,/^(thm NzUncached$/s/(CxIf (McWordEq saved McZero) miss CxNone)/(CxIf (McWordEq saved McZero) CxNone miss)/' NzUncached
mutate betarun-dispatch-let '/^(def NzCold /,/^(thm NzColdRead$/s/(word HxLet)/(word HxApp)/' NzColdRead
mutate betarun-dispatch-app '/^(def NzCold /,/^(thm NzColdRead$/s/(word HxApp)/(word HxLet)/' NzColdRead
mutate betarun-dispatch-kids '/^(def NzCold /,/^(thm NzColdRead$/s/depth x y) CxNone/depth y x) CxNone/' NzColdRead
mutate betarun-load '/^(thm NzColdRead$/,$s/give mid paid b0 tag b2 found/give mid paid b0 tag b1 found/' NzColdRead
mutate betarun-after '/^(thm NzDoneRead$/,$s/MmAfter D KNil d S U start path/MmAfter D KNil d U S start path/' NzDoneRead
mutate betarun-endpoint '/^(thm NzDoneRead$/,$s/MmReduced D KNil d S U t v start head/MmReduced D KNil d S U v t start head/' NzDoneRead
mutate betarun-input '/^(thm NzInput$/,$s/(use ready live syntax reach)/(use ready syntax live reach)/' NzInput
mutate betarun-syntax-order '/^(thm NzSyntax$/,$s/(lam (r Rw1) (r Rw2))/(lam (r Rw2) (r Rw1))/' NzSyntax
mutate betarun-syntax-shift '/^(thm NzSyntax$/,$s/F S j layout bound/F S (BiS j) layout bound/' NzSyntax
mutate betarun-syntax-tag '/^(thm NzSyntax$/,$s/(F j) (word Pk9) got tag)/(F j) (word Pk10) got tag)/' NzSyntax
mutate betajoin-chain-app '/^(thm NzChain$/,$s/(McReverse t (KApp x y) term/(McReverse t (KApp y x) term/' NzChain
mutate betajoin-chain-lam '/^(thm NzChain$/,$s/(NzBeta D x a u y z v/(NzBeta D x u a y z v/' NzChain
mutate betajoin-chain-arg '/^(thm NzChain$/,$s/(McReverse y arg same/(McReverse arg y same/' NzChain
mutate betajoin-chain-final '/^(thm NzChain$/,/^  (fn /s/(MrReduce D KNil t v)/(MrReduce D KNil t z)/' NzChain
mutate betajoin-app-parent '/^(thm NzApplication$/,$s/NzAppKids view safe tree word idx addr code h t/NzAppKids view safe tree word idx addr code h x/' NzApplication
mutate betajoin-app-load '/^(thm NzApplication$/,$s/stride frame app ready reach live first last tag/stride frame app ready reach live last first tag/' NzApplication
mutate betajoin-lam-load '/^(thm NzLambda$/,$s/stride frame syntax ready live first tag/stride frame syntax ready live last tag/' NzLambda
mutate betajoin-lam-tag '/^(thm NzLambda$/,$s/layout ready parent distinct tag/layout ready parent tag distinct/' NzLambda
mutate betajoin-move-heaps '/^(thm NzMove$/,$s/MmAdvance D KNil d S T y/MmAdvance D KNil d T S y/' NzMove
mutate betajoin-move-safe '/^(thm NzMove$/,$s/input after path/input ready path/' NzMove
mutate betajoin-move-live '/^(thm NzMove$/,$s/dst syntax/live syntax/' NzMove
mutate betajoin-move-path '/^(thm NzPath$/,$s/second P (first P start step)/first P (second P start step)/' NzPath
mutate betajoin-open '/^(thm NzReplay$/,$s/code node F u y k H n z/code node F y u k H n z/' NzReplay
mutate betajoin-depth '/^(thm NzReplay$/,$s/valid z (BiS depth) H n G j v/valid z depth H n G j v/' NzReplay
mutate betajoin-paths '/^(thm NzReplay$/,$s/second P (first P begin step) step/first P (second P begin step) step/' NzReplay
mutate betajoin-budget '/^(thm NzReplay$/,$s/give H z G j v graph safeG/give H z G n v graph safeG/' NzReplay
mutate betatree-tag-lam '/^(thm NzDistinct$/,$s/(equation KLam /(equation KApp /' NzDistinct
mutate betatree-tag-app '/^(thm NzDistinct$/,$s/(equation KApp /(equation KLam /' NzDistinct
mutate betatree-tag-observe '/^(thm NzDistinct$/,$s/no no yes no no VEmpty/no no no yes no VEmpty/' NzDistinct
mutate betatree-tag-set '/^(thm NzDistinct$/,$s/(VOneIn th VEmpty)/(VOneIn th (VOne VEmpty))/' NzDistinct
mutate betatree-finish-body '/^(thm NzFinish$/,$s/nat ready reach su moved body/nat ready reach moved su body/' NzFinish
mutate betatree-finish-value '/^(thm NzFinish$/,$s/(give next j v/(give G j v/' NzFinish
mutate betatree-finish-store '/^(thm NzFinish$/,$s/pick h t G v writes input good/pick h x G v writes input good/' NzFinish
mutate betatree-finish-path '/^(thm NzFinish$/,$s/S T V path rest/S T V rest path/' NzFinish
mutate betatree-finish-domain '/^(thm NzFinish$/,$s/(d T f) (d T a) (d T u)/(d T f) (d T u) (d T a)/' NzFinish
mutate betatree-redex-parent '/^(thm NzRedex$/,$s/h t depth x y F f a u k ok/h t depth y x F f a u k ok/' NzRedex
mutate betatree-redex-child '/^(thm NzRedex$/,$s/valid x (BiS depth) h mid F k f/valid x (BiS depth) h b F k f/' NzRedex
mutate betatree-redex-kind '/^(thm NzRedex$/,$s/at0 at2 kind syntax distinct/at2 at0 kind syntax distinct/' NzRedex
mutate betatree-redex-arg '/^(thm NzRedex$/,$s/sy term good path end first lam su typed/sx term good path end first lam su typed/' NzRedex
mutate betatree-redex-domain '/^(thm NzRedex$/,$s/(demand mid F k f paid got kind/(demand mid F k a paid got kind/' NzRedex
mutate betatree-redex-wrong-type '/^(def NzDemand /,/^(thm NzRedex$/s/(MrInf D KNil (d (view h) y) (d (view F) a))/(MrInf D KNil (d (view h) y) (d (view F) u))/' NzRedex
mutate betatree-move-demand '/^(def NzStep /,/^(thm NzAdvance$/s/NzDemand D d view word idx addr rec t depth h b/NzDemand D d view word idx addr rec t depth G b/' NzAdvance
mutate betatree-advance-kind '/^(thm NzAdvance$/,$s/key word lam app/key word app lam/' NzAdvance
mutate betatree-advance-prior '/^(thm NzAdvance$/,$s/(other t depth h b G n v/(other t depth h n G b v/' NzAdvance
mutate betatree-advance-proof '/^(thm NzAdvance$/,$s/beta branch argument nat input/beta branch argument nat/' NzAdvance
mutate betatree-sound-case '/^(thm NzSound$/,$s/letcode app lam syntax/letcode lam app syntax/' NzSound
mutate betatree-sound-recur '/^(thm NzSound$/,$s/advance t depth h b G n v run/advance t depth h b G n t run/' NzSound
mutate betatree-sound-heaps '/^(thm NzSound$/,$s/safe h t G v rank/safe G t h v rank/' NzSound
mutate betawarm-self-transport '/^(thm NzSelfTree$/,$s/(exit (fn H RwAddr j BiI w MsWord (MrInf D KNil source (domain H w))) arg)/(exit (fn H RwAddr j BiI w MsWord (MrInf D KNil source (domain H y))) arg)/' NzSelfTree
mutate betawarm-self-tree '/^(thm NzSelfTree$/,$s/t BiZ h b G n v (inr/t BiZ h b h n v (inr/' NzSelfTree
mutate betawarm-self-domain '/^(thm NzSelfTree$/,/^  (fn /s/(A (BiS (idx x)))/(A (BiS (idx y)))/' NzSelfTree
mutate betawarm-depth-diff '/^(thm NzSuccRoom$/,$s/CxSubtractBack (BiS n) Pk1 n/CxSubtractBack (BiS n) Pk1 BiZ/' NzSuccRoom
mutate betawarm-depth-cap '/^(thm NzSuccRoom$/,$s/give n cap sub nat plus/give (BiS n) cap sub nat plus/' NzSuccRoom
mutate betawarm-depth-step '/^(thm NzDepth$/,$s/NzSuccRoom n pos/NzSuccRoom Pk1 pos/' NzDepth
mutate betawarm-hit-limit '/^(thm NzWarm$/,$s/(BiLt HmHeadLimit Pk1) CxNone/(BiLt HmHeadLimit Pk2) CxNone/' NzWarm
mutate betawarm-hit-pay '/^(thm NzWarm$/,$s/(CxOkSub max b Pk1 n/(CxOkSub max b Pk1 b/' NzWarm
mutate betawarm-hit-field '/^(thm NzWarm$/,$s/(let saved (F (FxFive a))/(let saved (F (FgThird a))/' NzWarm
mutate betawarm-hit-fuel '/^(thm NzWarm$/,$s/(cached (P h n) value)/(cached (P h b) value)/' NzWarm
mutate betawarm-memo-depth '/^(thm NzMemo$/,$s/(JzGrow step t Pk1/(JzGrow step t BiZ/' NzMemo
mutate betawarm-memo-side '/^(thm NzMemo$/,$s/(inl prior (And cold typed) hit)/(inr prior (And cold typed) hit)/' NzMemo
mutate betawarm-memo-room '/^(thm NzMemo$/,$s/nat cap three five loose cached nz/nat cap five three loose cached nz/' NzMemo
mutate betawarm-memo-exit '/^(thm NzMemo$/,$s/value (P h n t)/value (P h b t)/' NzMemo
mutate betawarm-loose '/^(thm NzZero$/,$s/HzAdd max size i Pk3 a/HzAdd max size j Pk3 a/' NzZero
mutate betawarm-closed '/^(thm NzZero$/,$s/CxOkGet ptr size c free/CxOkGet ptr size a free/' NzZero
mutate betawarm-zero-value '/^(thm NzZero$/,$s/(give h m y/(give h m u/' NzZero
mutate betawarm-zero-swap '/^(thm NzZero$/,$s/len node u y h m/len node y u h m/' NzZero
mutate betawarm-zero-guard '/^(thm NzZero$/,$s/(one (BiLt Pk1) bad)/(one (BiLt BiZ) bad)/' NzZero
mutate betawarm-dispatch-memo '/^(thm NzDispatch$/,$s/(get Pk5 (FxFive i) probe five/(get Pk3 (FgThird i) probe three/' NzDispatch
mutate betawarm-dispatch-load '/^(thm NzDispatch$/,$s/(get Pk2 q (arm (F i) x) two/(get Pk2 q (arm (F i) y) two/' NzDispatch
mutate betawarm-dispatch-kids '/^(thm NzDispatch$/,$s/(CxOkYes app (beta x y)/(CxOkYes app (beta y x)/' NzDispatch
mutate betawarm-dispatch-pay '/^(thm NzDispatch$/,$s/h (BiS m) m ok/h (BiS m) (BiS m) ok/' NzDispatch
mutate betavalue-call-handle '/^(thm NzCall$/,$s/(give h m x head/(give h m y head/' NzCall
mutate betavalue-call-field '/^(thm NzCall$/,$s/(CxOkGet ptr size j body h m ok/(CxOkGet ptr size i body h m ok/' NzCall
mutate betavalue-call-debit '/^(thm NzCall$/,$s/(HzAdd max max BiZ Pk1 Pk1 call h (BiS m) ok/(HzAdd max max BiZ Pk1 Pk1 call h m ok/' NzCall
mutate betavalue-call-child '/^(thm NzCall$/,$s/(rec x Pk1 h (BiS m) H b f)/(rec y Pk1 h (BiS m) H b f)/' NzCall
mutate betavalue-return-depth '/^(thm NzReturn$/,$s/HzAdd max max BiZ Pk1 Pk1/HzAdd max max BiZ Pk1 BiZ/' NzReturn
mutate betavalue-return-charge '/^(thm NzReturn$/,$s/give h n y call/give h (BiS n) y call/' NzReturn
mutate betavalue-return-arg '/^(thm NzReturn$/,$s/rec y j/rec t j/' NzReturn
mutate betavalue-return-field '/^(thm NzReturn$/,$s/(idx t) v G/(idx y) v G/' NzReturn
mutate betavalue-return-save '/^(thm NzReturn$/,$s/max (idx t) y h n ok room done/max (idx t) t h n ok room done/' NzReturn
mutate betavalue-example-first '/^(thm NzExample$/,$s/memo x h m nm capB/memo x h p np capP/' NzExample
mutate betavalue-example-last '/^(thm NzExample$/,$s/memo y h n nat capP/memo y h m nm capB/' NzExample
mutate betavalue-example-slot '/^(thm NzExample$/,/^  (fn /s/(addr h (FxFive i)) y/(addr h (FgThird i)) y/' NzExample
mutate betavalue-example-open '/^(thm NzExample$/,$s/u y h p resume/y u h p resume/' NzExample
mutate betavalue-example-tree '/^(thm NzExample$/,$s/t h start next n y typed cold/t h start next n x typed cold/' NzExample
mutate betavalue-example-bind '/^(def NzRows /,/^(thm NzExample$/s/(let u (F (BiS (BiS j)))/(let u (F (BiS j))/' NzExample
mutate betavalue-example-budget '/^(thm NzExample$/,/^  (fn /s/(BiS (BiS (BiS (BiS n)))) next n y/(BiS (BiS (BiS n))) next n y/' NzExample
mutate betavalue-arg-row '/^(thm NzArgument$/,$s/h t layout ready parent tag/h x layout ready parent tag/' NzArgument
mutate betavalue-arg-kid '/^(thm NzArgument$/,$s/right (seen x) (seen y) kids/left (seen x) (seen y) kids/' NzArgument
mutate betavalue-original-heap '/^(thm NzIdentity$/,$s/McReverse z (d U y) move/McReverse (d U y) z move/' NzIdentity
mutate betavalue-original-live '/^(thm NzIdentity$/,$s/U y reach path arg/U y reach path live/' NzIdentity
mutate betavalue-original-set '/^(thm NzIdentity$/,$s/(VMove B A (KDen L a r)/(VMove B A (KDen L z r)/' NzIdentity
mutate betavalue-computed-call '/^(thm NzComputed$/,$s/step advance t BiZ h b G n y/step advance t Pk1 h b G n y/' NzComputed
mutate betavalue-computed-memo '/^(thm NzComputed$/,$s/CxWrite pick h slot y mux/CxWrite pick h slot x mux/' NzComputed
mutate betavalue-computed-type '/^(thm NzComputed$/,$s/h t G y a rank/h t G y (d S t) rank/' NzComputed
mutate sortrows-ascend-level '/^(thm OzAscent$/,$s/sort KNil i finite/sort KNil UvZero UvFiniteZero/' OzAscent
mutate sortrows-ascend-bound '/^(thm OzAscent$/,$s/sort KNil i finite/sort KNil i UvFiniteZero/' OzAscent
mutate sortrows-typed-sort '/^(thm OzTyped$/,$s/OzAscent D UvZero UvFiniteZero/OzAscent D (UvSucc UvZero) (UvFiniteSucc UvZero UvFiniteZero)/' OzTyped
mutate sortrows-typed-domain '/^(thm OzTyped$/,$s/McReverse a s ty/McReverse x z term/' OzTyped
mutate sortrows-typed-arg '/^(thm OzTyped$/,$s/McReverse x z term/McReverse a s ty/' OzTyped
mutate sortrows-domain-side '/^(thm OzDomain$/,$s/(let a (F (BiS j))/(let a (F (BiS (BiS j)))/' OzDomain
mutate sortrows-domain-outer '/^(thm OzDomain$/,$s/layout ready parent app/layout ready parent lam/' OzDomain
mutate sortrows-domain-inner '/^(thm OzDomain$/,$s/layout ready sx distinct lam/layout ready sy distinct lam/' OzDomain
mutate sortrows-domain-arg '/^(thm OzDomain$/,$s/(let sy (right/(let sy (left/' OzDomain
mutate sortrows-level-load '/^(thm OzSort$/,$s/(read j layout b1 result/(read i layout b0 result/' OzSort
mutate sortrows-tag-load '/^(thm OzSort$/,$s/(read i layout b0) tag)/(read j layout b1) tag)/' OzSort
mutate sortrows-row-base '/^(thm OzSort$/,$s/(PyExtract d S t m key word levels live/(PyExtract d S McZero m key word levels zero/' OzSort
mutate sortrows-tag-value '/^(thm OzSort$/,$s/(word Pk1) (read i layout b0)/(word Pk2) (read i layout b0)/' OzSort
mutate sortpair-zero '/^(thm OzPair$/,$s/(zero term (rv/(one term (rv/' OzPair
mutate sortpair-one '/^(thm OzPair$/,$s/(one ty (sv/(zero ty (sv/' OzPair
mutate sortpair-row-y '/^(thm OzPair$/,$s/ready reach arg r0 r1 rt/ready reach domain r0 r1 rt/' OzPair
mutate sortpair-row-a '/^(thm OzPair$/,$s/ready reach domain s0 s1 st/ready reach domain r0 r1 st/' OzPair
mutate sortpair-one-value '/^(def OzLevels /,/^(thm OzPair$/s/(McWordEq (F (BiS s)) (word Pk1))/(McWordEq (F (BiS s)) McZero)/' OzPair
mutate sortpair-infer '/^(thm OzApply$/,$s/infer (KPi a a)/infer a/' OzApply
mutate sortpair-head '/^(thm OzApply$/,$s/head KNil (KPi a a)/head KNil a/' OzApply
mutate sortpair-child '/^(thm OzApply$/,$s/consume a (argument/consume a (function/' OzApply
mutate sortpair-compare '/^(thm OzApply$/,$s/same KNil a/same KNil y/' OzApply
mutate sortpair-open '/^(thm OzApply$/,$s/(same KNil a) open/(same KNil a) term/' OzApply
mutate sortpair-arm '/^(thm OzApply$/,$s/app KNil f y a/app2 KNil f y a/' OzApply
mutate sortpair-refl '/^(thm OzApply$/,$s/run head same/run same head/' OzApply
mutate sortpair-first '/^(thm OzSkip$/,$s/KzZero word idx x fits first/KzZero word idx x fits second/' OzSkip
mutate sortpair-second '/^(thm OzSkip$/,$s/KzZero word idx z fits second/KzZero word idx z fits first/' OzSkip
mutate sortpair-skip '/^(thm OzSkip$/,$s/KzSkip arg BiZ body/KzSkip body BiZ body/' OzSkip
mutate sortpair-quote '/^(thm OzSkip$/,$s/(quote h y ready sy)/(quote h a ready sa)/' OzSkip
mutate sortinfer-limit '/^(thm OzRoom$/,$s/left (BiLt j size)/left (BiLt i size)/' OzRoom
mutate sortinfer-sum '/^(thm OzRoom$/,$s/PdPlus i k j/PdPlus i j k/' OzRoom
mutate sortinfer-row '/^(thm OzClosed$/,$s/(let s (idx a)/(let s (idx y)/' OzClosed
mutate sortinfer-field '/^(thm OzClosed$/,$s/closed))))/sv))))/' OzClosed
mutate sortinfer-top-row '/^(thm OzTop$/,$s/atoms g h u/atoms g h McZero/' OzTop
mutate sortinfer-top-zero '/^(thm OzTop$/,$s/layout read ready su tag zero/layout read ready su zero tag/' OzTop
mutate sortinfer-local '/^(thm OzTopLocal$/,$s/index BiZ KTop BqZero/index Pk1 KTop BqZero/' OzTopLocal
mutate sortinfer-close '/^(thm OzLambda$/,$s/MlSortClose c i v/MlSortClose c (UvSucc i) v/' OzLambda
mutate sortinfer-ascend '/^(thm OzLambda$/,$s/OzAscent D i finite/OzAscent D (UvSucc i) finite/' OzLambda
mutate sortinfer-head '/^(thm OzLambda$/,$s/atom KNil B/atom KNil A/' OzLambda
mutate sortinfer-domain '/^(thm OzInfer$/,$s/McReverse a A domain/McReverse A a domain/' OzInfer
mutate sortinfer-body '/^(thm OzInfer$/,$s/KLam a body/KLam body a/' OzInfer
mutate sortinfer-apply '/^(thm OzInfer$/,$s/OzApply D t x y a/OzApply D t y x a/' OzInfer
mutate sortinfer-value '/^(thm OzEntry$/,$s/layout ready seen obs distinct/layout ready seen obs syntax/' OzEntry
mutate sortinfer-argument '/^(thm OzEntry$/,$s/ready reach domain arg pairRows/ready reach arg domain pairRows/' OzEntry
mutate sortinfer-successor '/^(thm OzEntry$/,$s/OzTyped D (d S y) (d S a) zero succ/OzTyped D (d S a) (d S y) zero succ/' OzEntry
mutate sortapp-parent '/^(thm OzCheck$/,$s/t Pk10 KApp stride frame appcode/t Pk10 KApp stride frame lamcode/' OzCheck
mutate sortapp-lam '/^(thm OzCheck$/,$s/layout ready sx distinct lam/layout ready sy distinct lam/' OzCheck
mutate sortapp-bounds '/^(thm OzCheck$/,$s/bound j x2/bound i t2/' OzCheck
mutate sortapp-domain '/^(thm OzCheck$/,$s/OzClosed word idx addr len h y a/OzClosed word idx addr len h a y/' OzCheck
mutate sortapp-bound '/^(thm OzCheck$/,$s/ready su var index/ready su var one/' OzCheck
mutate sortapp-skip '/^(thm OzCheck$/,$s/quote ready sa sy first second/quote ready sy sa first second/' OzCheck
mutate sortapp-order '/^(thm OzCheck$/,$s/(d S t) (d S x) (d S y) (d S a) (d S u)/(d S t) (d S x) (d S y) (d S u) (d S a)/' OzCheck
mutate sortapp-typed '/^(thm OzCheck$/,$s/term function top domain typed opened/term function top domain typed/' OzCheck
mutate sortapp-tree '/^(thm OzComputed$/,$s/node t h n rank/node t h b rank/' OzComputed
mutate sortapp-tag '/^(thm OzComputed$/,$s/NzDistinct th key word lam app/NzDistinct th key word app lam/' OzComputed
mutate sortapp-level '/^(thm OzComputed$/,$s/input obs pairRows app lam/input obs pairRows lam app/' OzComputed
mutate sortapp-value '/^(thm OzComputed$/,$s/domain has proof/value has proof/' OzComputed
mutate sortapp-equal '/^(thm OzComputed$/,$s/value equal eq/domain equal eq/' OzComputed
mutate sortapp-member '/^(thm OzComputed$/,$s/domain valid member/value valid member/' OzComputed
mutate sortapp-model '/^(thm OzComputed$/,$s/value same den/domain same den/' OzComputed
mutate sortapp-steps '/^(thm OzComputed$/,/^  (fn /s/(let b (BiS (BiS (BiS (BiS n))))/(let b (BiS (BiS (BiS n)))/' OzComputed
mutate typedmemo-column '/^(thm QzCached$/,$s/(FsSix (idx t))/(FxFive (idx t))/' QzCached
mutate typedmemo-target '/^(thm QzCached$/,$s/t v reach/v t reach/' QzCached
mutate typedmemo-word '/^(thm QzCached$/,$s/ty saved/head saved/' QzCached
mutate typedmemo-offset '/^(thm QzCached$/,$s/S i pre bound/S (idx t) pre bound/' QzCached
mutate typedmemo-live '/^(thm QzCached$/,$s/use live syntax/use live live/' QzCached
mutate typedmemo-slot '/^(def QzSlot /,/^(thm QzArgument$/s/FsSix (idx y)/FxFive (idx y)/' QzArgument
mutate typedmemo-nz '/^(thm QzArgument$/,$s/stride range layout live syntax reach bound nz/stride range layout live syntax reach bound match/' QzArgument
mutate typedmemo-read '/^(thm QzArgument$/,$s/(addr F) F T y/(addr F) F T a/' QzArgument
mutate typedmemo-app-tag '/^(thm QzSeen$/,$s/(word Pk10)/(word Pk9)/' QzSeen
mutate typedmemo-app-kids '/^(thm QzSeen$/,$s/rec t depth x y/rec t depth y x/' QzSeen
mutate typedmemo-app-load '/^(thm QzSeen$/,$s/code h t layout/code h x layout/' QzSeen
mutate typedmemo-app-call '/^(thm QzSeen$/,$s/n v nat cold goal/n v nat input goal/' QzSeen
mutate typedmemo-first-depth '/^(thm QzFirst$/,$s/(valid x (BiS depth)/(valid x depth/' QzFirst
mutate typedmemo-first-entry '/^(thm QzFirst$/,$s/h x ready reach sx/h x ready reach sy/' QzFirst
mutate typedmemo-first-move '/^(thm QzFirst$/,$s/h y F ready reach sy/h x F ready reach sx/' QzFirst
mutate typedmemo-first-end '/^(thm QzFirst$/,$s/(use good end moved same)/(use good reach moved same)/' QzFirst
mutate typedmemo-seen-heap '/^(def QzObserved /,/^(thm QzDemand$/s/QzSlot idx addr len G y/QzSlot idx addr len h y/' QzDemand
mutate typedmemo-seen-child '/^(def QzObserved /,/^(thm QzDemand$/s/QzSlot idx addr len G y/QzSlot idx addr len G x/' QzDemand
mutate typedmemo-seen-domain '/^(def QzObserved /,/^(thm QzDemand$/s/(R (BiS (idx v)))/(R (BiS (BiS (idx v))))/' QzDemand
mutate typedmemo-reverse '/^(thm QzDemand$/,$s/McReverse (d S y) (d T y) same/McReverse (d T y) (d S y) same/' QzDemand
mutate typedmemo-post '/^(thm QzDemand$/,$s/after end search slot/ready reach search slot/' QzDemand
mutate typedmemo-apply '/^(thm QzDemand$/,$s/observed mid F k f paid got lam/observed mid F k y paid got lam/' QzDemand
mutate memohead-slot '/^(def QzStep /,/^(thm QzEmbed$/s/QzObserved word idx addr len rec t depth h b/QzObserved word idx addr len rec t depth G b/' QzEmbed
mutate memohead-prior '/^(def QzStep /,/^(thm QzEmbed$/s/JzStep word idx addr len max pick replace rec t depth h b G n v/JzStep word idx addr len max pick replace rec t depth G b h n v/' QzEmbed
mutate memohead-prior-step '/^(thm QzEmbed$/,$s/(inl old (And beta typed))/(inr old (And beta typed))/' QzEmbed
mutate memohead-embed '/^(thm QzEmbed$/,$s/layout valid nat input run obs/layout valid nat input run step/' QzEmbed
mutate memohead-demand '/^(thm QzEmbed$/,$s/pair beta typed run demand/pair beta typed run obs/' QzEmbed
mutate memohead-depth '/^(thm QzAdvance$/,$s/t depth h b G n v typed nat input/t depth G b h n v typed nat input/' QzAdvance
mutate memohead-input '/^(thm QzAdvance$/,$s/layout valid nat input run/layout valid nat input nat/' QzAdvance
mutate memohead-rec '/^(thm QzAdvance$/,$s/writes rec valid/writes rec run/' QzAdvance
mutate memohead-tag '/^(thm QzAdvance$/,$s/letcode app lam syntax/letcode lam app syntax/' QzAdvance
mutate memohead-proof '/^(thm QzSound$/,$s/JzInduct D d view safe step advance/JzInduct D d view safe step writes/' QzSound
mutate memohead-exit '/^(thm QzSound$/,$s/h t G v rank constants/h v G t rank constants/' QzSound
mutate memohead-domain '/^(thm QzSound$/,$s/letcode app lam syntax/app letcode lam syntax/' QzSound
mutate synthapp-tag '/^(def SzFields /,/^(thm SzProduct$/s/(word Pk8)/(word Pk7)/' SzProduct
mutate synthapp-first '/^(def SzFields /,/^(thm SzProduct$/s/CxAdd max i Pk1/CxAdd max i Pk2/' SzProduct
mutate synthapp-second '/^(def SzFields /,/^(thm SzProduct$/s/CxGet ptr size l (use a)/CxGet ptr size l (fn u MsWord (use u a))/' SzProduct
mutate synthapp-guard '/^(def SzFields /,/^(thm SzProduct$/s/CxNone)) h/(use k k))) h/' SzProduct
mutate synthapp-product '/^(thm SzProduct$/,$s/give bound product/give bound live/' SzProduct
mutate synthapp-loose '/^(thm SzTail$/,$s/(let row (idx z)/(let row (idx t)/' SzTail
mutate synthapp-slot '/^(thm SzTail$/,$s/(let q (FsSix a)/(let q (FsSix row)/' SzTail
mutate synthapp-store '/^(thm SzTail$/,$s/(CxSet pick ptr j z/(CxSet pick ptr j t/' SzTail
mutate synthapp-bound '/^(thm SzTail$/,$s/give nz live clear last ret/give nz last clear live ret/' SzTail
mutate synthapp-code '/^(thm SzCode$/,/^  (fn /s/SxApply word idx addr len max pick replace infer head equal t depth k x y/SxApply word idx addr len max pick replace infer head equal t depth k y x/' SzCode
mutate synthapp-depth '/^(thm SzNext$/,$s/PdNext BiS depth BiZ depth/PdNext BiS depth BiZ BiZ/' SzNext
mutate synthapp-heaps '/^(thm SzCompared$/,$s/give U j v G m got yes next/give G j v U m got yes next/' SzCompared
mutate synthapp-equal '/^(thm SzCompared$/,$s/SzPass equal a v BiZ after/SzPass equal v a BiZ after/' SzCompared
mutate synthapp-result '/^(thm SzFunction$/,$s/give U j ft H m f tag got whnf/give U j f H m ft tag got whnf/' SzFunction
mutate synthapp-start '/^(thm SzFunction$/,$s/SzNext inj sep max depth call h b ok next/SzNext inj sep max BiZ call h b ok next/' SzFunction
mutate synthapp-opening '/^(thm SzOpened$/,$s/replace u y G m resume/replace y u G m resume/' SzOpened
mutate synthapp-tail '/^(thm SzOpened$/,$s/pick t z H b ok tail/pick t z G b ok tail/' SzOpened
mutate synthapp-budget '/^(thm SzOpened$/,$s/pick t z H b ok tail/pick t z H m ok tail/' SzOpened
mutate synthapp-return '/^(thm SzOpened$/,$s/give H b z bound zero call/give H b y bound zero call/' SzOpened
mutate synthtrace-first '/^(thm SzTrace$/,$s/give U j ft H m f V p v G l B n z/give U j f H m ft V p v G l B n z/' SzTrace
mutate synthtrace-heap '/^(thm SzTrace$/,$s/give U j ft H m f V p v G l B n z/give U j ft H m f G p v V l B n z/' SzTrace
mutate synthtrace-budget '/^(thm SzTrace$/,$s/give U j ft H m f V p v G l B n z/give U j ft H m f V p v G n B l z/' SzTrace
mutate synthtrace-opening '/^(thm SzTrace$/,$s/pick replace t y u G l ok tail/pick replace t u y G l ok tail/' SzTrace
mutate synthtrace-check '/^(thm SzTrace$/,$s/tag got reduced live pi first second arg yes/tag got reduced live pi first second arg got/' SzTrace
mutate synthtrace-head '/^(thm SzApplyRule$/,$s/shape (W KNil ft)/shape (W KNil f)/' SzApplyRule
mutate synthtrace-pi '/^(thm SzApplyRule$/,$s/inspect a u product/inspect u a product/' SzApplyRule
mutate synthtrace-argument '/^(thm SzApplyRule$/,$s/consume v (argument/consume a (argument/' SzApplyRule
mutate synthtrace-conversion '/^(thm SzApplyRule$/,$s/(equal I W C Q rules) open/(head I W C Q rules) open/' SzApplyRule
mutate synthtrace-profile '/^(thm SzApplyRule$/,$s/app KNil x y z run/app2 KNil x y z run/' SzApplyRule
mutate synthcalls-infer '/^(thm SzCalled$/,$s/valid x i h b U j ft call/valid x i h j U b ft call/' SzCalled
mutate synthcalls-live '/^(thm SzCalled$/,$s/safe U ft ready/safe U x ready/' SzCalled
mutate synthcalls-result '/^(thm SzCalled$/,$s/MmInferred D KNil d S T x ft/MmInferred D KNil d T S x ft/' SzCalled
mutate synthcalls-domain '/^(thm SzArgument$/,$s/safe H a V domain/safe H y V domain/' SzArgument
mutate synthcalls-comparison '/^(thm SzArgument$/,$s/check a v V p G l/check v a V p G l/' SzArgument
mutate synthcalls-step '/^(thm SzArgument$/,$s/NzPath D d T U W path next/NzPath D d T U W next path/' SzArgument
mutate synthcalls-invariant '/^(thm SzArgument$/,$s/d T U reach path a live/d T U reach path y live/' SzArgument
mutate synthcalls-equal '/^(thm SzArgument$/,$s/MmCompared D KNil d U W a v/MmCompared D KNil d W U a v/' SzArgument
mutate synthcalls-cache '/^(thm SzStore$/,$s/MmStore D KNil d V W McI/MmStore D KNil d V W McW/' SzStore
mutate synthcalls-type '/^(thm SzStore$/,/^  (fn /s/FsSix (idx t)/FsSix (idx v)/' SzStore
mutate synthcalls-target '/^(thm SzStore$/,$s/(opened W after)/(opened V before)/' SzStore
mutate synthcalls-path '/^(thm SzStore$/,$s/NzPath D d S V W path tail/NzPath D d S V W tail path/' SzStore
mutate synthcalls-write '/^(thm SzStore$/,$s/writes G t v moved dst/writes G t t moved src/' SzStore
mutate synthcalls-row '/^(thm SzSyntax$/,$s/(syntax (r Rw1) (r Rw2))/(syntax (r Rw2) (r Rw1))/' SzSyntax
mutate synthcalls-shape '/^(thm SzPi$/,$s/h t Pk8 KPi/h t Pk8 KLam/' SzPi
mutate synthcalls-binder '/^(thm SzPi$/,$s/h t BiS layout/h t BiStay layout/' SzPi
mutate synthcalls-bounds '/^(thm SzPi$/,$s/reach live first last tag/reach live first first tag/' SzPi
mutate synthcalls-encoding '/^(thm SzDistinct$/,$s/no yes no no no/no no yes no no/' SzDistinct
mutate synthcalls-tag '/^(thm SzDistinct$/,$s/equation KPi/equation KLam/' SzDistinct
mutate synthpath-origin '/^(thm SzInvoke$/,$s/infer x i h b U j ft valid/infer ft i h b U j ft valid/' SzInvoke
mutate synthpath-reduce '/^(thm SzInvoke$/,$s/weak ft BiZ U j H m f/weak ft BiZ h j H m f/' SzInvoke
mutate synthpath-join '/^(thm SzInvoke$/,$s/NzPath D d S T W path next/NzPath D d S T W next path/' SzInvoke
mutate synthpath-body '/^(thm SzOpen$/,$s/move u seenU/move y seenU/' SzOpen
mutate synthpath-children '/^(thm SzOpen$/,$s/readyG su sy limit/readyG sy su limit/' SzOpen
mutate synthpath-heap '/^(thm SzOpen$/,$s/node G u y l B n z/node H u y l B n z/' SzOpen
mutate synthpath-carry '/^(thm SzOpen$/,$s/NzPath D d S T U pathHG pathGB/NzPath D d S T U pathGB pathHG/' SzOpen
mutate synthpath-equation '/^(thm SzOpen$/,$s/(d T u) body/(d T u) arg/' SzOpen
mutate synthpath-type '/^(thm SzOpen$/,$s/(d T u) t (d U z)/(d T u) t (d T z)/' SzOpen
mutate synthpath-transport '/^(thm SzFinish$/,$s/McReverse (d S y) (d T y) kept/McReverse (d T y) (d S y) kept/' SzFinish
mutate synthpath-argument '/^(thm SzFinish$/,$s/term fun reduce shape/term arg reduce shape/' SzFinish
mutate synthpath-opening '/^(thm SzFinish$/,$s/MfGraphOpen (d T u) q (d W z)/MfGraphOpen (d T a) q (d W z)/' SzFinish
mutate synthpath-store '/^(thm SzFinish$/,$s/pick h t B z/pick h t B v/' SzFinish
mutate synthpath-packed '/^(thm SzPost$/,$s/(packed G U after)/(packed F S before)/' SzPost
mutate synthpath-memos '/^(thm SzPost$/,$s/domain pre post old new write/domain pre post new old write/' SzPost
mutate synthpath-address '/^(thm SzPost$/,$s/FsPlus (idx t)/FsPlus (idx v)/' SzPost
mutate synthpath-post '/^(thm SzStoreOk$/,$s/N ptr view pick h t v/N ptr view pick h v t/' SzStoreOk
mutate synthpath-base '/^(thm SzStoreOk$/,$s/pre post base mux live bound/post pre base mux live bound/' SzStoreOk
mutate syntharm-writes '/^(thm SzSaved$/,$s/writes B t z moved live/writes B z t moved live/' SzSaved
mutate syntharm-key '/^(thm SzSaved$/,$s/McOld S T extend) z live/McOld S T extend) t live/' SzSaved
mutate syntharm-source '/^(thm SzSaved$/,$s/safe h t B input ready/safe h z B input ready/' SzSaved
mutate syntharm-operands '/^(thm SzBranch$/,$s/(A j0) x y h b ok run/(A j0) y x h b ok run/' SzBranch
mutate syntharm-product '/^(thm SzBranch$/,$s/stride frame pi layout/stride frame app layout/' SzBranch
mutate syntharm-invoke '/^(thm SzBranch$/,$s/x iDepth h b U j ft H m f/x depth h b U j ft H m f/' SzBranch
mutate syntharm-domain '/^(thm SzBranch$/,$s/equal y a iDepth H m V/equal y u iDepth H m V/' SzBranch
mutate syntharm-time '/^(thm SzBranch$/,$s/H u y G l B n z quote/H u y G m B n z quote/' SzBranch
mutate syntharm-open '/^(thm SzBranch$/,$s/H u y G l B n z quote/H y u G l B n z quote/' SzBranch
mutate syntharm-comparison '/^(thm SzBranch$/,$s/typed yes graph bound/typed pass graph bound/' SzBranch
mutate syntharm-saved '/^(thm SzBranch$/,$s/found bound out/found loose out/' SzBranch
mutate syntharm-miss '/^(thm SzMiss$/,$s/hit empty R/hit closed R/' SzMiss
mutate syntharm-budget '/^(thm SzMiss$/,$s/CxMemo ptr len max a miss h mid/CxMemo ptr len max a miss h b/' SzMiss
mutate syntharm-debit '/^(thm SzMiss$/,$s/give mid (FgCharged/give b (FgCharged/' SzMiss
mutate syntharm-loose '/^(thm SzMiss$/,$s/pos bound live/pos bound valid/' SzMiss
mutate syntharm-slot '/^(thm SzMiss$/,$s/slot bound valid/slot bound live/' SzMiss
mutate syntharm-fields '/^(thm SzMiss$/,$s/JzFetched inj sep ptr len max a choose/JzFetched inj sep ptr len max a (fn k MsWord x MsWord y MsWord (choose k y x))/' SzMiss
mutate syntharm-hit '/^(thm SzHitRead$/,$s/give mid (FgSumSix/give b (FgSumSix/' SzHitRead
mutate syntharm-reload '/^(thm SzHitRead$/,$s/a r again (fn i/a p slot (fn i/' SzHitRead
mutate syntharm-cold '/^(thm SzHitRead$/,$s/(F i) McZero)) empty/(F i) McZero)) closed/' SzHitRead
mutate syntharm-cached '/^(thm SzHit$/,$s/FhCached D KNil d S t z reach/FhCached D KNil d S z t reach/' SzHit
mutate syntharm-memo '/^(thm SzHit$/,$s/row Rw6) z ty saved/row Rw6) z head saved/' SzHit
mutate syntharm-syntax '/^(thm SzHitRow$/,$s/row syntax/row hit/' SzHitRow
mutate syntharm-rec '/^(thm SzSelect$/,$s/pass Pk7 arm/pass Pk6 arm/' SzSelect
mutate syntharm-prim '/^(thm SzSelect$/,$s/pass (BiS (BiS Pk11)) num/pass (BiS Pk11) num/' SzSelect
mutate syntharm-skip '/^(thm SzSelect$/,$s/pass Pk1 named run/pass Pk1 local run/' SzSelect
mutate synthtree-bound '/^(thm SzDecide$/,$s/valid hit/live hit/' SzDecide
mutate synthtree-field '/^(thm SzDecide$/,$s/slot zero empty/slot zero closed/' SzDecide
mutate synthtree-budget '/^(thm SzDecide$/,$s/a miss h mid ok check/a miss h b ok check/' SzDecide
mutate synthtree-cold '/^(thm SzAdvance$/,$s/t depth h mid E r w/t depth h b E r w/' SzAdvance
mutate synthtree-order '/^(thm SzAdvance$/,$s/arm (F a) (F (BiS a)) (F (BiS (BiS a)))/arm (F a) (F (BiS (BiS a))) (F (BiS a))/' SzAdvance
mutate synthtree-hit '/^(thm SzAdvance$/,$s/t depth h b E r w stride/w depth h b E r w stride/' SzAdvance
mutate synthtree-row '/^(thm SzAdvance$/,$s/types h t input slot present/types E w input slot present/' SzAdvance
mutate synthtree-route '/^(thm SzAdvance$/,$s/h mid ok route/h b ok route/' SzAdvance
mutate synthtree-arity '/^(thm SzInduct$/,$s/SzTyped D d view safe A x B v/SzTyped D d view safe A v B x/' SzInduct
mutate synthtree-induction '/^(thm SzInduct$/,$s/JzIn D d view safe A x/JzIn D d view safe B x/' SzInduct
mutate synthtree-path '/^(thm SzJudgment$/,$s/MmAfter D KNil d S T reach path/MmAfter D KNil d T S reach path/' SzJudgment
mutate synthtree-inference '/^(thm SzJudgment$/,$s/MmInferred D KNil d S T t w/MmInferred D KNil d S T w t/' SzJudgment
mutate synthtree-membership '/^(thm SzJudgment$/,$s/constants KNil term ty typed/constants KNil ty term typed/' SzJudgment
mutate synthtree-head '/^(thm SzSound$/,$s/letcode app lam lambda/letcode pi lam lambda/' SzSound
mutate synthtree-writes '/^(thm SzSound$/,$s/built stride mux frame room/built stride mux frame heads/' SzSound
mutate synthtree-decoder '/^(thm SzSound$/,$s/app pi syntax quote layout/pi app syntax quote layout/' SzSound
mutate synthtree-guard '/^(thm SzSound$/,$s/types weak check/types weak weak/' SzSound
mutate synthtree-tree '/^(thm SzSound$/,$s/advance t depth h b E r w/advance t depth E b h r w/' SzSound
mutate synthtree-judgment '/^(thm SzSound$/,$s/safe h t E w rank/safe h w E t rank/' SzSound
mutate cmpstep-depth '/^(thm TzCode$/,/^  (fn /s/Pk3 FgLimit BiZ Pk1/Pk3 HmHeadLimit BiZ Pk1/' TzCode
mutate cmpstep-charge '/^(thm TzEnter$/,$s/CxMinus max b Pk1 pay/CxMinus max b Pk2 pay/' TzEnter
mutate cmpstep-budget '/^(thm TzEnter$/,$s/give mid (FgCharged/give b (FgCharged/' TzEnter
mutate cmpstep-tag '/^(thm TzSkipped$/,$s/ptr size (idx a) (test second)/ptr size (idx v) (test second)/' TzSkipped
mutate cmpstep-bypass '/^(thm TzSkipped$/,$s/CxBypass cond rest h b ok kind/CxBypass cond rest h b ok tag/' TzSkipped
mutate cmpstep-exit '/^(thm TzPairRead$/,$s/give U j x H m y first other/give U j y H m x first other/' TzPairRead
mutate cmpstep-mid '/^(thm TzPairRead$/,/^  (fn /s/head v BiZ U j H m y/head v BiZ h j H m y/' TzPairRead
mutate cmpstep-same '/^(thm TzTrace$/,$s/direct mid cost/direct b cost/' TzTrace
mutate cmpstep-fuel '/^(thm TzTrace$/,$s/h mid ok later/h b ok later/' TzTrace
mutate cmpstep-heap '/^(thm TzTrace$/,$s/reduce mid U j x H m y/reduce mid H j x U m y/' TzTrace
mutate cmpstep-cost '/^(thm TzTrace$/,$s/charge mid) same/charge b) same/' TzTrace
mutate cmpstep-projection '/^(thm TzRules$/,$s/refl head/atom head/' TzRules
mutate cmpstep-reflexive '/^(thm TzRefl$/,$s/(left (KRefl C)/(right (KRefl C)/' TzRefl
mutate cmpstep-through '/^(thm TzThrough$/,$s/KNil x y u v (first/KNil x y v u (first/' TzThrough
mutate cmpstep-next '/^(thm TzHeads$/,$s/U v G y reachU second/h v G y reachU second/' TzHeads
mutate cmpstep-right '/^(thm TzHeads$/,$s/reached pathHU v liveV/reached pathHU a liveA/' TzHeads
mutate cmpstep-left '/^(thm TzHeads$/,$s/T E x reachU pathUG/T E y reachU pathUG/' TzHeads
mutate cmpstep-path '/^(thm TzHeads$/,$s/S T E pathHU pathUG/S T E pathUG pathHU/' TzHeads
mutate cmpstep-result '/^(thm TzHeads$/,$s/compare (d E z)/compare (d T z)/' TzHeads
mutate cmpstep-order '/^(thm TzCompare$/,$s/MmProject D KNil d U McC a v/MmProject D KNil d U McC v a/' TzCompare
mutate cmpstep-move '/^(thm TzCompare$/,$s/(move v start path dst/(move a start path src/' TzCompare
mutate cmpstep-valid '/^(thm TzCompare$/,$s/(after I W C Q rules)/(compare I W C Q rules)/' TzCompare
mutate cmpstep-operands '/^(thm TzCompare$/,$s/finish reach src dst path/finish reach dst src path/' TzCompare
mutate cmpstep-entry '/^(thm TzEquality$/,$s/weak a BiZ h mid U j x/weak a BiZ h b U j x/' TzEquality
mutate cmpstep-input '/^(thm TzEquality$/,$s/safe h v U second good path/safe h a U first good path/' TzEquality
mutate cmpstep-tail '/^(thm TzEquality$/,$s/weak v BiZ U j H m y/weak v BiZ h j H m y/' TzEquality
mutate cmpstep-true '/^(thm TzEquality$/,$s/TzRefl D (d S a)/TzRefl D (d S v)/' TzEquality
mutate cmpsound-fuel '/^(thm TzDirect$/,$s/CxOkSub max Pk1 Pk1 BiZ/CxOkSub max Pk1 Pk1 Pk1/' TzDirect
mutate cmpsound-same '/^(thm TzDirect$/,$s/CxOkYes same (CxSome McZero) rest h BiZ/CxOkYes same (CxSome McZero) rest h Pk1/' TzDirect
mutate cmpsound-guard '/^(thm TzDirect$/,$s/CxOkNo (BiEq Pk1 BiZ)/CxOkNo (BiEq BiZ BiZ)/' TzDirect
mutate cmpsound-exhausted '/^(thm TzEmpty$/,$s/head a v depth h BiZ G n run/head a v depth h Pk1 G n run/' TzEmpty
mutate cmpsound-before '/^(thm TzEmpty$/,$s/CxBypass (BiEq BiZ BiZ) sub/CxBypass (BiEq BiZ Pk1) sub/' TzEmpty
mutate cmpsound-step '/^(thm TzSound$/,$s/letcode app lam lambda/letcode pi lam lambda/' TzSound
mutate cmpsound-reduce '/^(thm TzSound$/,$s/tree code node equal t depth h b E r w/tree code node equal t depth E b h r w/' TzSound
mutate cmpsound-check '/^(thm TzSound$/,$s/types check run nat input/types weak run nat input/' TzSound
mutate cmpsound-heap '/^(thm TzSound$/,$s/addr len max head weak/addr len max head reduce/' TzSound
mutate cmpsound-term '/^(thm TzSound$/,$s/tree code node equal t depth h b E r w/tree code node equal w depth h b E r t/' TzSound
mutate structread-base '/^(thm UzReads$/,$s/CxPlus max j off/CxPlus max i off/' UzReads
mutate structread-order '/^(thm UzReads$/,$s/sum one (fn/sum two (fn/' UzReads
mutate structread-load '/^(thm UzReads$/,$s/ptr size r right/ptr size l right/' UzReads
mutate structread-kind '/^(thm UzTested$/,$s/Pk9) body last/Pk8) body last/' UzTested
mutate structread-operand '/^(thm UzTested$/,$s/size j (tail k)/size i (tail k)/' UzTested
mutate structread-choice '/^(thm UzTested$/,$s/check R (done Pk9)/check R (done Pk8)/' UzTested
mutate structread-tag '/^(thm UzCode$/,/^  (fn /s/Pk8 Pk9 Pk10/Pk9 Pk8 Pk10/' UzCode
mutate structread-left '/^(thm UzCode$/,/^  (fn /s/Pk1 Pk10 Pk1/Pk2 Pk10 Pk1/' UzCode
mutate structread-right '/^(thm UzCode$/,/^  (fn /s/Pk1 Pk10 Pk1/Pk1 Pk10 Pk2/' UzCode
mutate structread-dispatch '/^(thm UzLast$/,/^  (fn /s/McWordEq k (word Pk10)/McWordEq k (word Pk9)/' UzLast
mutate structread-after '/^(thm UzLast$/,/^  (fn /s/H m G n/H n G n/' UzLast
mutate structread-args '/^(thm UzLast$/,/^  (fn /s/rec (F i) (F j)/rec (F j) (F i)/' UzLast
mutate structread-functions '/^(thm UzStart$/,/^  (fn /s/rec (F i) (F j)/rec (F i) (F i)/' UzStart
mutate structread-depth '/^(thm UzStart$/,/^  (fn /s/(BiS depth) h b H m/depth h b H m/' UzStart
mutate structread-step '/^(thm UzStart$/,/^  (fn /s/depth k) H m ok/depth k) h m ok/' UzStart
mutate structread-saved '/^(thm UzTrace$/,$s/same (fn tag MsWord/app (fn tag MsWord/' UzTrace
mutate structread-heap '/^(thm UzTrace$/,/^  (fn /s/FbAt (addr H) H/FbAt (addr h) h/' UzTrace
mutate structread-handoff '/^(thm UzTrace$/,/^  (fn /s/H m G n/H b G n/' UzTrace
mutate structread-continuation '/^(thm UzTrace$/,/^  (fn /s/ok G n McZero/ok H m McZero/' UzTrace
mutate structapp-app '/^(thm UzApp$/,$s/congr KNil x y w z/congr KNil x y z w/' UzApp
mutate structapp-functions '/^(thm UzApp$/,$s/(args I W C Q rules)/(functions I W C Q rules)/' UzApp
mutate structapp-term '/^(thm UzApp$/,$s/McReverse u (KApp x w) first/McReverse u (KApp x w) second/' UzApp
mutate structapp-intermediate '/^(thm UzHeads$/,$s/valid v BiZ U j G n y/valid v BiZ h b G n y/' UzHeads
mutate structapp-transfer '/^(thm UzHeads$/,$s/second (BiSelf BiZ) moved/second (BiSelf BiZ) inputV/' UzHeads
mutate structapp-live '/^(thm UzHeads$/,$s/reachG keep liveY/reachG liveX liveY/' UzHeads
mutate structapp-reduction '/^(thm UzHeads$/,$s/(moveX (MrReduce D KNil (d S a)) reduceA)/reduceA/' UzHeads
mutate structapp-separate '/^(thm UzChild$/,$s/tagLaw a b k x y same/tagLaw a b k y x same/' UzChild
mutate structapp-child '/^(thm UzChild$/,$s/(child x y)/(child y x)/' UzChild
mutate structapp-low '/^(thm UzCompact$/,$s/field Pk1 j q1 b1/field Pk1 k q1 b1/' UzCompact
mutate structapp-high '/^(thm UzCompact$/,$s/field Pk2 k q2 b2/field Pk2 k q1 b2/' UzCompact
mutate structapp-read '/^(thm UzFunction$/,$s/(read H t stride/(read h t stride/' UzFunction
mutate structapp-keep '/^(thm UzFunction$/,$s/McKeyKeep S T pre/McKeyKeep T S pre/' UzFunction
mutate structapp-address '/^(thm UzFunction$/,$s/(G i) (G j) (G k) app tagLaw/(G i) (G k) (G j) app tagLaw/' UzFunction
mutate structapp-old '/^(thm UzFunction$/,$s/(old (word Pk10)) src)/(old (word Pk10)) dst)/' UzFunction
mutate structapp-kind '/^(thm UzLeft$/,$s/safe h t Pk10/safe h t Pk9/' UzLeft
mutate structapp-input '/^(thm UzLeft$/,$s/NzInput D d view safe h x/NzInput D d view safe h y/' UzLeft
mutate structapp-side '/^(thm UzLeft$/,$s/(left (KzSeen view h x)/(right (KzSeen view h x)/' UzLeft
mutate structapp-bound '/^(thm UzMoved$/,$s/after end parent fit bound2 kind/after end parent fit fit kind/' UzMoved
mutate structapp-preserve '/^(thm UzMoved$/,$s/move x liveX/move u liveX/' UzMoved
mutate structapp-direction '/^(thm UzMoved$/,$s/McBack x u same/McBack u x same/' UzMoved
mutate structapp-shape '/^(thm UzMoved$/,$s/shape (d T t) (d T z)/shape (d T t) (d S z)/' UzMoved
mutate structapp-relation '/^(thm UzChecked$/,/^  (fn /s/d S a) (d S v/d S v) (d S a/' UzChecked
mutate structapp-start '/^(thm UzChecked$/,$s/MmAfter D KNil d S T/MmAfter D KNil d T S/' UzChecked
mutate structapp-proof '/^(thm UzChecked$/,$s/MdTrue proof (fn/MdTrue body (fn/' UzChecked
mutate structapp-fuel '/^(thm UzBlock$/,$s/H m G n valid second/H b G n valid second/' UzBlock
mutate structapp-hypothesis '/^(thm UzBlock$/,$s/succ argL argR/succ argR argL/' UzBlock
mutate structapp-children '/^(thm UzBlock$/,$s/one two functions args/one two args functions/' UzBlock
mutate structapp-state '/^(thm UzBlock$/,$s/d S x) (d S y) (d T w)/d S x) (d S y) (d S w)/' UzBlock
mutate structapp-path '/^(thm UzBlock$/,$s/path tail)/tail path)/' UzBlock
mutate structstep-argument '/^(def UzPair /,/^(thm UzPairRead$/s/(head v second)/(head a second)/' UzPairRead
mutate structstep-result '/^(def UzPair /,/^(thm UzPairRead$/s/(rest x y)/(rest y x)/' UzPairRead
mutate structstep-level '/^(def UzStep /,/^(thm UzEnter$/s/rec x y depth/rec x y (BiS depth)/' UzEnter
mutate structstep-charge '/^(def UzStep /,/^(thm UzEnter$/s/TxBudget TxCharge/TxCharge TxBudget/' UzEnter
mutate structstep-return '/^(thm UzPairRead$/,$s/give U j x H m y first/give U j x U m y first/' UzPairRead
mutate structstep-rest '/^(thm UzPairRead$/,$s/give U j x H m y first/give U j x H j y first/' UzPairRead
mutate structstep-budget '/^(thm UzEnter$/,$s/TzSkipped word idx addr len a v pairCall h mid/TzSkipped word idx addr len a v pairCall h b/' UzEnter
mutate structstep-sides '/^(thm UzEnter$/,$s/reduce mid U j x H m y/reduce mid U j y H m x/' UzEnter
mutate structstep-left '/^(thm UzAdvance$/,$s/weak first second left right/weak second first left right/' UzAdvance
mutate structstep-live '/^(thm UzAdvance$/,$s/reach liveX liveY nat tail/reach liveX liveX nat tail/' UzAdvance
mutate structstep-block '/^(thm UzAdvance$/,$s/max rec x y depth H m G n/max rec x y depth U j G n/' UzAdvance
mutate structstep-through '/^(thm UzAdvance$/,$s/reduceA reduceV)/reduceV reduceA)/' UzAdvance
mutate structstep-grow '/^(thm UzGrow$/,$s/t v depth h b H n run/t v depth h b H b run/' UzGrow
mutate structstep-include '/^(thm UzGrow$/,$s/child P closed/child P child/' UzGrow
mutate structstep-inputs '/^(thm UzInduct$/,$s/safe before y/safe after y/' UzInduct
mutate structstep-invariant '/^(thm UzInduct$/,$s/d x y (view before)/d y x (view before)/' UzInduct
mutate structstep-induct '/^(thm UzEquality$/,$s/UzInduct D d view safe step advance/UzInduct D d view safe step weak/' UzEquality
mutate structstep-depth '/^(thm UzEquality$/,$s/proof a v BiZ/proof a v Pk1/' UzEquality
mutate structstep-target '/^(thm UzEquality$/,$s/h b G n run (BiSelf BiZ/h b h n run (BiSelf BiZ/' UzEquality
mutate structstep-contract '/^(thm UzSound$/,$s/stride frame app application layout tagLaw weak/stride frame app application layout tagLaw reduce/' UzSound
mutate structstep-syntax '/^(thm UzSound$/,$s/stride frame app application layout tagLaw weak/stride frame app syntax layout tagLaw weak/' UzSound
mutate structstep-allocation '/^(thm UzSound$/,$s/alloc types check run/alloc types weak run/' UzSound
mutate structstep-output '/^(thm UzSound$/,/^  (fn /s/KxHas D KNil term ty/KxHas D KNil ty term/' UzSound
mutate plainhead-ptr '/^(thm VzAvoided$/,$s/CxRead (addr h) (len h) i/CxRead (addr h) (len h) (BiS i)/' VzAvoided
mutate plainhead-tag '/^(thm VzAvoided$/,/^  (fn /s/McWordEq k (word tag)/McWordEq k k/' VzAvoided
mutate plainhead-branch '/^(thm VzAvoided$/,$s/CxBypass (McWordEq k (word tag))/CxBypass (McWordEq k k)/' VzAvoided
mutate plainhead-skip '/^(thm VzSkip$/,$s/right diff out/left diff out/' VzSkip
mutate plainhead-index '/^(thm VzSkip$/,$s/VzAvoided word idx addr len f tag/VzAvoided word idx addr len f BiZ/' VzSkip
mutate plainhead-prefix '/^(thm VzCode$/,/^  (fn /s/Pk1 Pk9 Pk6/Pk1 Pk6 Pk9/' VzCode
mutate plainhead-make '/^(thm VzCode$/,/^  (fn /s/Pk6 Pk10 Pk10 Pk10/Pk6 Pk9 Pk10 Pk10/' VzCode
mutate plainhead-rec '/^(thm VzCode$/,/^  (fn /s/Pk6 Pk10 Pk10 Pk10/Pk6 Pk10 Pk10 Pk9/' VzCode
mutate plainhead-save '/^(thm VzSave$/,/^  (fn /s/addr G q) v/addr G q) f/' VzSave
mutate plainhead-load '/^(thm VzSave$/,$s/skip (avoid save) G m ok first/skip (avoid save) G m ok run/' VzSave
mutate plainhead-spine '/^(thm VzSave$/,$s/skip save G m ok second/skip save G m ok first/' VzSave
mutate plainhead-fun '/^(thm VzTrace$/,/^  (fn /s/rec x (BiS depth)/rec y (BiS depth)/' VzTrace
mutate plainhead-rebuild '/^(thm VzTrace$/,/^  (fn /s/f y F j G m v/f y h j G m v/' VzTrace
mutate plainhead-heap '/^(thm VzTrace$/,/^  (fn /s/addr G q/addr F q/' VzTrace
mutate plainhead-handle '/^(thm VzTrace$/,$s/G m v first made/G m f first made/' VzTrace
mutate plainhead-guard '/^(thm VzColdRead$/,$s/HmEnter inj sep ptr size max a depth/HmEnter inj sep ptr size max a b/' VzColdRead
mutate plainhead-state '/^(thm VzColdRead$/,$s/use h mid ok cold/use h b ok cold/' VzColdRead
mutate plainhead-kind '/^(thm VzColdRead$/,$s/CxProceed app (neutral x y)/CxProceed app (neutral y x)/' VzColdRead
mutate plaincall-rule '/^(thm VzNeutral$/,$s/neutral KNil f h x/neutral KNil h f x/' VzNeutral
mutate plaincall-arg '/^(thm VzNeutral$/,$s/neutral KNil f h x/neutral KNil f h h/' VzNeutral
mutate plaincall-heap '/^(thm VzJoin$/,$s/VzNeutral D (d S x) (d T f) (d S y)/VzNeutral D (d S x) (d T f) (d T y)/' VzJoin
mutate plaincall-live '/^(thm VzJoin$/,$s/MmAdvance D KNil d S T y/MmAdvance D KNil d S T x/' VzJoin
mutate plaincall-reduce '/^(thm VzJoin$/,$s/(built (MrReduce D KNil source)/(decoded (MrReduce D KNil source)/' VzJoin
mutate plaincall-operands '/^(thm VzReadNode$/,$s/(app f y) P/(app y f) P/' VzReadNode
mutate plaincall-unfold '/^(thm VzReadNode$/,$s/McUnfold d S v/McUnfold d S f/' VzReadNode
mutate plaincall-order '/^(thm VzRebuild$/,$s/build f y F j G m v/build y f F j G m v/' VzRebuild
mutate plaincall-decode '/^(thm VzRebuild$/,$s/word key T f y v/word key S f y v/' VzRebuild
mutate plaincall-path '/^(thm VzRebuild$/,$s/move f reach path liveF/move f reach path liveY/' VzRebuild
mutate plaincall-move '/^(thm VzRebuild$/,$s/KApp x (d T y)/KApp x (d S y)/' VzRebuild
mutate plaincall-child '/^(thm VzPublish$/,$s/depth nat) child/depth nat) input/' VzPublish
mutate plaincall-held '/^(thm VzPublish$/,$s/liveF keep made/liveF liveY made/' VzPublish
mutate plaincall-combine '/^(thm VzPublish$/,$s/path liveY decoded first built/path liveY decoded first decoded/' VzPublish
mutate plaincall-target '/^(thm VzPublish$/,$s/idx addr len pick h t G v/idx addr len pick h t F v/' VzPublish
mutate plaincall-head '/^(thm VzCall$/,$s/frame app layout ready/frame app layout reach/' VzCall
mutate plaincall-initial '/^(thm VzCall$/,$s/t x y depth h mid/t x y depth h b/' VzCall
mutate plaincall-result '/^(thm VzCall$/,$s/sx sy call made bound/sy sx call made bound/' VzCall
mutate plaincall-post '/^(thm VzCall$/,$s/ret post/ret goal/' VzCall
mutate plaincall-prior '/^(thm VzAdvance$/,$s/E r w known nat input/E r w known b input/' VzAdvance
mutate plaincall-dispatch '/^(thm VzAdvance$/,$s/stride frame layout app build writes valid/stride frame layout app build writes prior/' VzAdvance
mutate plaincall-input '/^(thm VzAdvance$/,$s/writes valid nat input/writes valid nat run/' VzAdvance
mutate plaincall-branch '/^(thm VzSound$/,$s/node replace) extend/node replace) reduce/' VzSound
mutate plaincall-store '/^(thm VzSound$/,$s/app build headWrites reduce/app build heads reduce/' VzSound
mutate plaincall-synthesis '/^(thm VzSound$/,$s/alloc writes types weak check/alloc writes types reduce check/' VzSound
mutate plaincall-statement '/^(thm VzSound$/,/^  (fn /s/KsMember L term ty/KsMember L ty term/' VzSound
mutate appnode-args '/^(thm WzRoute$/,$s/L h Pk10 f y S A v U B/L h Pk10 y f S A v U B/' WzRoute
mutate appnode-bucket '/^(thm WzRoute$/,$s/L h Pk10 f y S A v U B/L h Pk10 f y S A v U A/' WzRoute
mutate appnode-tag '/^(thm WzRoute$/,$s/EzNode inj sep d raw key flag word idx at Pk10/EzNode inj sep d raw key flag word idx at Pk9/' WzRoute
mutate appnode-post '/^(thm WzRoute$/,$s/                  updated)/                  table)/' WzRoute
mutate appnode-reuse '/^(thm WzNode$/,$s/RwNodeHit m key S k f y/RwNodeHit m key S k y f/' WzNode
mutate appnode-link '/^(thm WzNode$/,$s/first z pre links/z first pre links/' WzNode
mutate appnode-new '/^(thm WzNode$/,$s/addr n k f y loose/addr n k y f loose/' WzNode
mutate appnode-children '/^(thm WzNode$/,$s/liveF liveY reserved/liveY liveF reserved/' WzNode
mutate appnode-step '/^(thm WzNode$/,$s/(step S T base/(step T S base/' WzNode
mutate appnode-cache '/^(thm WzNode$/,$s/KNil d S T read edit/KNil d S T read fresh/' WzNode
mutate appnode-table '/^(thm WzObserved$/,$s/input out stride/input input stride/' WzObserved
mutate appnode-slot '/^(thm WzObserved$/,$s/G v L h input/G v L L input/' WzObserved
mutate appnode-key '/^(thm WzObserved$/,$s/word f y S v U zero/word y f S v U zero/' WzObserved
mutate appnode-path '/^(thm WzObserved$/,$s/give after path live row post/give after path live row table/' WzObserved
mutate appnode-flow '/^(thm WzBuild$/,$s/G m v stride frame zero/G j v stride frame zero/' WzBuild
mutate appnode-inputs '/^(thm WzBuild$/,$s/reach liveF liveY made/reach liveY liveF made/' WzBuild
mutate appnode-result '/^(thm WzBuild$/,$s/give good path live row/give good path live table/' WzBuild
mutate appnode-lift '/^(thm WzSound$/,$s/node limit buckets stride frame zero app trace/node limit buckets stride frame zero app alloc/' WzSound
mutate appnode-profile '/^(thm WzSound$/,$s/quote layout alloc build types/quote layout alloc trace types/' WzSound
mutate appnode-semantic '/^(thm WzSound$/,/^  (fn /s/KsMember L term ty/KsMember L ty term/' WzSound
mutate spinescan-push '/^(thm XzInspect$/,$s/step l r a b/step l r b a/' XzInspect
mutate spinescan-base '/^(thm XzInspect$/,$s/(SpWord root) (SpWord root)/(SpWord x) (SpWord root)/' XzInspect
mutate spinescan-tail '/^(thm XzInspect$/,$s/more a b tail/more b a tail/' XzInspect
mutate spinescan-gate '/^(thm XzGated$/,$s/ptr size (idx x) (test right)/ptr size (idx y) (test right)/' XzGated
mutate spinescan-right '/^(thm XzGated$/,$s/ptr size (idx y) (test yes) h/ptr size (idx x) (test yes) h/' XzGated
mutate spinescan-tag '/^(thm XzGated$/,$s/(take a)/(take (SpWord y))/' XzGated
mutate spinescan-first '/^(thm XzFirst$/,$s/Pk1 i j use/Pk2 i j use/' XzFirst
mutate spinescan-first-pair '/^(thm XzFirst$/,$s/(one (idx x)) (one (idx y))/(one (idx y)) (one (idx x))/' XzFirst
mutate spinescan-first-use '/^(thm XzFirst$/,/^  (fn /s/(use (get x) (get y))/(use (get y) (get x))/' XzFirst
mutate spinescan-second '/^(thm XzSecond$/,$s/Pk2 i j use/Pk1 i j use/' XzSecond
mutate spinescan-second-pair '/^(thm XzSecond$/,$s/(two (idx x)) (two (idx y))/(two (idx y)) (two (idx x))/' XzSecond
mutate spinescan-second-use '/^(thm XzSecond$/,/^  (fn /s/(use (get x) (get y))/(use (get y) (get x))/' XzSecond
mutate spinescan-halt '/^(thm XzHalt$/,$s/McBack x u l/McBack u x l/' XzHalt
mutate spinescan-return '/^(thm XzHalt$/,$s/McBack y v r/McBack y u r/' XzHalt
mutate spinescan-match '/^(thm XzHalt$/,$s/eq (A u) base/eq (A y) base/' XzHalt
mutate spinescan-walk '/^(thm XzMeet$/,$s/push x y l r/push x y r l/' XzMeet
mutate spinescan-halt-root '/^(thm XzMeet$/,$s/XzHalt word idx addr h s t/XzHalt word idx addr h t s/' XzMeet
mutate spinescan-walk-step '/^(thm XzMeet$/,$s/max x y advance h b ok fields/max y x advance h b ok fields/' XzMeet
mutate spinescan-start '/^(thm XzCode$/,/^  (fn /s/BiZ Pk16/Pk1 Pk16/' XzCode
mutate spinescan-bound '/^(thm XzCode$/,/^  (fn /s/BiZ Pk16/BiZ Pk13/' XzCode
mutate spinescan-dec '/^(thm XzCode$/,/^  (fn /s/Pk1 Pk1/Pk1 Pk2/' XzCode
mutate spinescan-minus '/^(thm XzMinus$/,$s/CxMinus max tries Pk1 call/CxMinus max tries BiZ call/' XzMinus
mutate spinescan-pred '/^(thm XzMinus$/,$s/give j eq (BiDown/give tries eq (BiDown/' XzMinus
mutate spinescan-lower '/^(thm XzMinus$/,$s/BiDown inj BiZ j/BiDown inj Pk1 j/' XzMinus
mutate spinescan-next '/^(thm XzNext$/,$s/SzNext inj sep max depth sub/SzNext inj sep max tries sub/' XzNext
mutate spinescan-call '/^(thm XzNext$/,$s/XzMinus inj sep max tries (call (BiS depth))/XzMinus inj sep max tries (call depth)/' XzNext
mutate spinescan-depth '/^(thm XzNext$/,$s/(BiNext BiZ depth nat)/nat/' XzNext
mutate spineheap-separate '/^(thm XzNoTop$/,$s/(fn x KV y KV empty)/(fn x KV y KV top)/' XzNoTop
mutate spineheap-one '/^(thm XzNoTop$/,$s/(VOneIn th VEmpty)/(VOneIn th (VOne VEmpty))/' XzNoTop
mutate spineheap-sentinel '/^(thm XzNotApp$/,$s/(app x y)/(app y x)/' XzNotApp
mutate spineheap-unfold '/^(thm XzNotApp$/,$s/(McUnfold d S McZero decode live)/(McUnfold d S x decode live)/' XzNotApp
mutate spineheap-top '/^(thm XzNotApp$/,$s/(second (McSame KTop) first)/(first (McSame KTop) second)/' XzNotApp
mutate spineheap-zero '/^(thm XzFields$/,$s/McBack McZero t eq/McBack t McZero eq/' XzFields
mutate spineheap-shape '/^(thm XzFields$/,$s/(app x y)/(app y x)/' XzFields
mutate spineheap-fields '/^(thm XzFields$/,$s/leftEq rightEq first second/leftEq rightEq second first/' XzFields
mutate spineheap-keep '/^(thm XzLater$/,$s/McKeyKeep S T prefix/McKeyKeep T S prefix/' XzLater
mutate spineheap-later '/^(thm XzLater$/,$s/fields G t stride frame app th after (MmAfter D KNil d S T reach path) dst kind/fields G t stride frame app th after (MmAfter D KNil d S T reach path) dst tag/' XzLater
mutate spineheap-pair '/^(thm XzLater$/,$s/(B i) (B j) (B k)/(B i) (B k) (B j)/' XzLater
mutate spineheap-descend '/^(thm XzDescend$/,$s/ready reach fun/ready reach arg/' XzDescend
mutate spineheap-arg '/^(thm XzDescend$/,$s/ready reach arg/ready reach fun/' XzDescend
mutate spineheap-live '/^(thm XzDescend$/,$s/stride frame app th ready reach live tag/stride frame app th ready reach syntax tag/' XzDescend
mutate spineheap-walk '/^(thm XzWalk$/,$s/give BiZ (SpStart/give Pk1 (SpStart/' XzWalk
mutate spineheap-prior '/^(thm XzWalk$/,$s/prior leftIn rightIn/prior rightIn leftIn/' XzWalk
mutate spineheap-step '/^(thm XzWalk$/,$s/SpAdvance S root l r n appL appR/SpAdvance S root l r n appR appL/' XzWalk
mutate spineheap-at '/^(thm XzAtRoot$/,$s/SpAtRoot S root y n/SpAtRoot S root x n/' XzAtRoot
mutate spineheap-scan '/^(thm XzAtRoot$/,$s/SpScan S root t y n/SpScan S root t x n/' XzAtRoot
mutate spineheap-root '/^(thm XzAtRoot$/,$s/inputX inputY goal/inputY inputX goal/' XzAtRoot
mutate spineheap-carry '/^(thm XzCarry$/,$s/(let next (XzFun idx addr G)/(let next (XzFun idx addr h)/' XzCarry
mutate spineheap-child '/^(thm XzCarry$/,$s/let child (left/let child (right/' XzCarry
mutate spineheap-move '/^(thm XzCarry$/,$s/(step l r ll rr/(step l r rr ll/' XzCarry
mutate spineheap-first '/^(thm XzShift$/,$s/left first second/right first second/' XzShift
mutate spineheap-shift '/^(thm XzShift$/,$s/h f G child/h g G child/' XzShift
mutate spineheap-entry '/^(thm XzShift$/,$s/h f G child/h f G input/' XzShift
mutate spineheap-congruent '/^(thm XzCongruent$/,$s/move x funX sameX/move x funX sameY/' XzCongruent
mutate spineheap-heap '/^(thm XzCongruent$/,$s/(P (d T w))/(P (d S w))/' XzCongruent
mutate spineheap-decode '/^(thm XzCongruent$/,$s/decode y inputY fieldY/decode y inputY fieldX/' XzCongruent
mutate spineheap-head '/^(thm XzTrue$/,$s/UzPairRead head a v rest/UzPairRead head v a rest/' XzTrue
mutate spineheap-ordered '/^(thm XzTrue$/,$s/weak first second left right goal/weak first second right left goal/' XzTrue
mutate spineheap-depth '/^(thm XzTrue$/,$s/max rec x y depth H m G n/max rec y x depth H m G n/' XzTrue
mutate spineheap-kind '/^(def XzKinds /,/^(def XzReason /s/(word UxPi)/(word UxLam)/' XzDecide
mutate spineheap-exclude '/^(def XzKinds /,/^(def XzReason /s/(word UxApp)) CxNone (CxSome McZero)/(word UxApp)) (CxSome McZero) CxNone/' XzDecide
mutate spineheap-reject '/^(def XzTags /,/^(thm XzRejectRead$/s/(head v TxSecond)/(head a TxSecond)/' XzRejectRead
mutate spineheap-init '/^(def XzTags /,/^(thm XzRejectRead$/s/(head a TxFirst)/(head a Pk1)/' XzRejectRead
mutate spineheap-tag '/^(def XzTags /,/^(thm XzRejectRead$/s/(idx y) (XzKinds word k)/(idx x) (XzKinds word k)/' XzRejectRead
mutate spineheap-false '/^(thm XzFalse$/,$s/weak inputA inputV first second/weak inputV inputA first second/' XzFalse
mutate spineheap-second '/^(thm XzFalse$/,$s/weak inputA inputV first second/weak inputA inputV second first/' XzFalse
mutate spineheap-path '/^(thm XzFalse$/,$s/good path)/good reach)/' XzFalse
mutate spineheap-turn '/^(thm XzTurnRead$/,$s/XzFirst inj sep idx addr len max x y resume G n/XzFirst inj sep idx addr len max x y resume h b/' XzTurnRead
mutate spineheap-read '/^(thm XzTurnRead$/,$s/XzSecond inj sep idx addr len max x y step/XzSecond inj sep idx addr len max y x step/' XzTurnRead
mutate spineheap-break '/^(thm XzTurnRead$/,$s/reject j G n diff eq/reject j h b diff eq/' XzTurnRead
mutate spineheap-outcome '/^(thm XzTurnRead$/,$s/rec j McNo) a v d done/rec j McYes) a v d done/' XzTurnRead
mutate spineheap-run '/^(thm XzRun$/,$s/h b a v s t scan same/h b v a s t scan same/' XzRun
mutate spineheap-hit '/^(thm XzRun$/,$s/hit s G n u chain/hit s h b u chain/' XzRun
mutate spineheap-miss '/^(thm XzRun$/,$s/(walk s) next h b ok branch/(walk s) done h b ok branch/' XzRun
mutate spineproof-path '/^(thm XzFinish$/,$s/pair path proof move positive/pair path proof positive move/' XzFinish
mutate spineproof-exit '/^(thm XzFinish$/,/^  (fn /s/h x y G win)/h x y h win)/' XzFinish
mutate spineproof-condition '/^(thm XzFinish$/,/^  (fn /s/(-> win (MrCompare/(-> False (MrCompare/' XzFinish
mutate spineproof-yes '/^(thm XzYes$/,$s/valid tries McYes/valid tries McNo/' XzYes
mutate spineproof-same '/^(thm XzYes$/,$s/first second ready move/second first ready move/' XzYes
mutate spineproof-compare '/^(thm XzYes$/,$s/TzCompare D d view safe h x y G/TzCompare D d view safe h y x G/' XzYes
mutate spineproof-resume '/^(thm XzResume$/,$s/move a first/move a second/' XzResume
mutate spineproof-back '/^(thm XzResume$/,$s/(compare (d T a))/(compare (d S a))/' XzResume
mutate spineproof-splice '/^(thm XzResume$/,$s/NzPath D d S T U path next/NzPath D d S T U next path/' XzResume
mutate spineproof-join '/^(thm XzJoin$/,$s/tail funX funY ready move/tail funY funX ready move/' XzJoin
mutate spineproof-transfer '/^(thm XzJoin$/,$s/prior rest leftIn rightIn goal/prior rest rightIn leftIn goal/' XzJoin
mutate spineproof-shift '/^(thm XzJoin$/,$s/leftEq rightEq (functions ok)/rightEq leftEq (functions ok)/' XzJoin
mutate spineproof-peel '/^(thm XzPeel$/,$s/read x inputX tagX/read x inputX tagY/' XzPeel
mutate spineproof-walk '/^(thm XzPeel$/,$s/x y walk R/y x walk R/' XzPeel
mutate spineproof-fields '/^(thm XzPeel$/,$s/funX funY argX argY/argX argY funX funY/' XzPeel
mutate spineproof-root '/^(thm XzIterate$/,$s/McBack y root atY/McBack y root atX/' XzIterate
mutate spineproof-no '/^(thm XzIterate$/,$s/valid j McNo/valid j McYes/' XzIterate
mutate spineproof-child '/^(thm XzIterate$/,$s/valid j McYes/valid tries McYes/' XzIterate
mutate spineproof-heap '/^(thm XzIterate$/,$s/h root x y H G win/h root x y h G win/' XzIterate
mutate spineproof-loop '/^(thm XzLoopSafe$/,$s/walk first second/walk second first/' XzLoopSafe
mutate spineproof-tries '/^(thm XzLoopSafe$/,$s/max rec depth tries root G n u stride/max rec tries depth root G n u stride/' XzLoopSafe
mutate spineproof-exit-test '/^(thm XzLoopSafe$/,/^  (fn /s/McWordEq u root/McWordEq x root/' XzLoopSafe
mutate spineexit-entry '/^(thm XzEnter$/,$s/TzEnter inj sep max depth body/TzEnter inj sep max tries body/' XzEnter
mutate spineexit-scan '/^(thm XzEnter$/,$s/len x y scan next h m ok/len y x scan next h m ok/' XzEnter
mutate spineexit-budget '/^(thm XzEnter$/,$s/(try m paid positive)/(try b paid positive)/' XzEnter
mutate spineexit-heap '/^(thm XzCheck$/,$s/fallback H j/fallback h j/' XzCheck
mutate spineexit-fuel '/^(thm XzCheck$/,$s/fallback H j/fallback H m/' XzCheck
mutate spineexit-restart '/^(thm XzCheck$/,$s/XzResume D d view safe h x y H G/XzResume D d view safe h x y h G/' XzCheck
mutate spineexit-meet '/^(thm XzCheck$/,$s/proof eq/proof (SpWord root)/' XzCheck
mutate spineexit-grow '/^(thm XzGrow$/,$s/tries result x y depth h b G n run/depth result x y depth h b G n run/' XzGrow
mutate spineexit-flag '/^(thm XzGrow$/,$s/step j flag a v i/step j result a v i/' XzGrow
mutate spineexit-count '/^(thm XzGrow$/,$s/step j flag a v i before fuel after rest/step j flag a v i before rest after fuel/' XzGrow
mutate spineexit-induct '/^(thm XzInduct$/,$s/before a v after (McWon flag)/before a v after (McWon result)/' XzInduct
mutate spineexit-after '/^(thm XzInduct$/,$s/before a v after (McWon flag)/before a v before (McWon flag)/' XzInduct
mutate spineexit-typed '/^(thm XzChildren$/,$s/(typed x y)/(typed y x)/' XzChildren
mutate spineexit-pi '/^(thm XzChildren$/,$s/Pk8 piSyntax pi/Pk8 lamSyntax pi/' XzChildren
mutate spineexit-lam '/^(thm XzChildren$/,$s/lamDistinct lam/piDistinct lam/' XzChildren
mutate spineexit-app '/^(thm XzChildren$/,$s/Pk10 appSyntax app/Pk10 lamSyntax app/' XzChildren
mutate spineexit-tag '/^(thm XzDispatch$/,$s/(McWordEq t k)) self/(McWordEq k t)) self/' XzDispatch
mutate spineexit-dispatch '/^(thm XzDispatch$/,$s/inr lam app pass/inl lam app pass/' XzDispatch
mutate spineexit-right '/^(thm XzDispatch$/,$s/CxRead ptr size j/CxRead ptr size i/' XzDispatch
mutate spineexit-field '/^(thm XzDisagreeRead$/,$s/len max x y (use k)/len max y x (use k)/' XzDisagreeRead
mutate spineexit-disagree '/^(thm XzDisagreeRead$/,$s/x y depth k G n ok tail/x y depth k h b ok tail/' XzDisagreeRead
mutate spineexit-arg '/^(thm XzDisagreeRead$/,$s/(XzArg idx addr G x)/(XzArg idx addr h x)/' XzDisagreeRead
mutate spineexit-return '/^(thm XzDisagreeRead$/,$s/(take H m reject ret)/(take G n reject ret)/' XzDisagreeRead
mutate spineexit-bad '/^(thm XzDisagreeSafe$/,$s/(check McNo a v h b H j bad/(check McYes a v h b H j bad/' XzDisagreeSafe
mutate spineexit-pair '/^(thm XzDisagreeSafe$/,$s/H j A r bad px py/H j A r bad py px/' XzDisagreeSafe
mutate spineexit-read '/^(thm XzDisagreeSafe$/,$s/(arg H y) H j A r bad/(arg h y) H j A r bad/' XzDisagreeSafe
mutate spineexit-path '/^(thm XzDisagreeSafe$/,$s/(view A) move end)/(view A) end move)/' XzDisagreeSafe
mutate spinefinal-disagree '/^(thm XzNegativeSafe$/,$s/x y b U j a H m v/y x b U j a H m v/' XzNegativeSafe
mutate spinefinal-path '/^(thm XzNegativeSafe$/,$s/NzPath D d S V T path suffix/NzPath D d S V T suffix path/' XzNegativeSafe
mutate spinefinal-depth '/^(thm XzNegativeSafe$/,$s/max rec tries a v depth H m/max rec depth a v tries H m/' XzNegativeSafe
mutate spinefinal-ordinary '/^(thm XzOrdinarySafe$/,$s/XzYes D d view safe rec tries valid/XzYes D d view safe rec depth valid/' XzOrdinarySafe
mutate spinefinal-false '/^(thm XzOrdinarySafe$/,$s/mark McWon won compare/won compare/' XzOrdinarySafe
mutate spinefinal-exit '/^(thm XzOrdinarySafe$/,$s/weak first second done goal keep/weak second first done goal keep/' XzOrdinarySafe
mutate spinefinal-step '/^(thm XzAdvance$/,$s/len max rec tries result x y depth next h b/len max rec depth result x y tries next h b/' XzAdvance
mutate spinefinal-next '/^(thm XzAdvance$/,$s/x y depth H m G n/x y depth h b G n/' XzAdvance
mutate spinefinal-head '/^(thm XzAdvance$/,$s/tagLaw (SzDistinct th key word pi app)/tagLaw (NzDistinct th key word lam app)/' XzAdvance
mutate spinefinal-eq '/^(thm XzEquality$/,$s/check x y BiZ h b G n/check x y Pk1 h b G n/' XzEquality
mutate spinefinal-count '/^(thm XzEquality$/,$s/(XzTree step) TxTries valid/(XzTree step) Pk1 valid/' XzEquality
mutate spinefinal-true '/^(thm XzEquality$/,$s/TxTries McYes x y BiZ/TxTries McNo x y BiZ/' XzEquality
mutate spinefinal-compare '/^(thm XzSound$/,$s/layout tagLaw pi syntax lam lambda/layout tagLaw pi lambda lam syntax/' XzSound
mutate spinefinal-build '/^(thm XzSound$/,$s/frame zero app trace/frame zero lam trace/' XzSound
mutate spinefinal-judgment '/^(thm XzSound$/,$s/h t E w rank constants input out/h w E t rank constants input out/' XzSound
mutate bindertail-depth '/^(thm YzDirectRead$/,$s/SzNext inj sep max depth call/SzNext inj sep max tries call/' YzDirectRead
mutate bindertail-debit '/^(thm YzDirectRead$/,$s/give n cost/give b cost/' YzDirectRead
mutate bindertail-compare '/^(thm YzDirectRead$/,$s/(CxSome McZero) CxNone h n ok branch/CxNone (CxSome McZero) h n ok branch/' YzDirectRead
mutate bindertail-body '/^(thm YzInvoke$/,$s/max replace t a h b resume/max replace a t h b resume/' YzInvoke
mutate bindertail-invoke '/^(thm YzInvoke$/,$s/give H m x/give h b x/' YzInvoke
mutate bindertail-local '/^(thm YzTailRead$/,$s/read u a (last x)/read u x (last x)/' YzTailRead
mutate bindertail-right '/^(thm YzTailRead$/,$s/read u a (last x) H m/read u a (last x) B c/' YzTailRead
mutate bindertail-return '/^(thm YzTailRead$/,$s/tries x y G n ok nat child/tries x y H m ok nat child/' YzTailRead
mutate bindertail-fresh '/^(thm YzInjective$/,$s/rowT nat freshT v/rowT nat freshU v/' YzInjective
mutate bindertail-open '/^(thm YzInjective$/,$s/BiZ u w openU/BiZ u w openT/' YzInjective
mutate bindertail-close '/^(thm YzInjective$/,$s/(BiKeepDet BiB) BiZ w t u/(BiKeepDet BiB) BiZ w u t/' YzInjective
mutate bindertail-current '/^(thm YzOpenBoth$/,$s/H m G n y right readyH/h b G n y right readyH/' YzOpenBoth
mutate bindertail-carry '/^(thm YzOpenBoth$/,$s/keep H G x after liveX/keep H G y after liveX/' YzOpenBoth
mutate bindertail-witness '/^(thm YzOpenBoth$/,$s/give (tree G x)/give (tree H x)/' YzOpenBoth
mutate bindertail-compose '/^(thm YzOpenBoth$/,$s/tree h H G before after/tree h H G after before/' YzOpenBoth
mutate bindertail-later '/^(thm YzBodies$/,$s/pull t sameT first/pull u sameU first/' YzBodies
mutate bindertail-tree '/^(thm YzBodies$/,$s/free h u ready seenU/free h u ready seenT/' YzBodies
mutate bindertail-quote '/^(thm YzBodies$/,$s/quote h t ready seenT/quote h u ready seenU/' YzBodies
mutate bindertail-serial '/^(thm YzAfter$/,$s/older t seenT/older u seenU/' YzAfter
mutate bindertail-after '/^(thm YzAfter$/,$s/left right eq goal/right left eq goal/' YzAfter
mutate bindertail-old '/^(thm YzAfter$/,$s/h b domain B c a ready/B c domain h b a ready/' YzAfter
mutate bindertail-rule '/^(thm YzBinder$/,$s/kind C prod fnc/kind C fnc prod/' YzBinder
mutate bindertail-context '/^(thm YzBinder$/,$s/(refl (KBind KNil a) f)/(refl KNil f)/' YzBinder
mutate bindertail-decode '/^(thm YzDecode$/,$s/(constructor x y)/(constructor y x)/' YzDecode
mutate bindertail-row '/^(thm YzDecode$/,$s/(McUnfold d S t (JzRead D d S reach) live P term)/(McUnfold d S x (JzRead D d S reach) live P term)/' YzDecode
mutate bindertail-stable '/^(thm YzStable$/,$s/right i a b k x y kind/right i a b k y x kind/' YzStable
mutate bindertail-key '/^(thm YzStable$/,$s/McKeyKeep S T pre t live/McKeyKeep T S pre t live/' YzStable
mutate bindertail-block '/^(thm YzBlockRead$/,$s/XzFirst inj sep idx addr len max x y/XzFirst inj sep idx addr len max y x/' YzBlockRead
mutate bindertail-args '/^(thm YzBlockRead$/,$s/(branch k a) H m ok more/(branch k a) h b ok more/' YzBlockRead
mutate bindertail-domain '/^(thm YzBlockRead$/,$s/CxBypass (app k) (tail a w z)/CxBypass (app k) (tail v w z)/' YzBlockRead
mutate binderproof-kids '/^(thm YzKids$/,$s/piSyntax lamSyntax syntax/lamSyntax piSyntax syntax/' YzKids
mutate binderproof-choice '/^(thm YzKids$/,$s/SzDistinct th key word pi app/NzDistinct th key word lam app/' YzKids
mutate binderproof-kind '/^(thm YzKids$/,$s/inl (is Pk8) other (eq is tag)/inl (is Pk8) other tag/' YzKids
mutate binderproof-agree '/^(thm YzAgree$/,$s/build y liveY tagY/build x liveX tagX/' YzAgree
mutate binderproof-pi '/^(thm YzAgree$/,$s/use KPi (BiSym i Pk8/use KLam (BiSym i Pk8/' YzAgree
mutate binderproof-lam '/^(thm YzAgree$/,$s/fnc (KCong KLam C) fnc/fnc (KCong KLam C) prod/' YzAgree
mutate binderproof-earlier '/^(thm YzEarlier$/,$s/move t bodyT/move t bodyU/' YzEarlier
mutate binderproof-stored '/^(thm YzEarlier$/,$s/McBack t v sameT/McBack t v sameU/' YzEarlier
mutate binderproof-body '/^(thm YzEarlier$/,$s/eq P (eqT P value)/eq P (eqU P value)/' YzEarlier
mutate binderproof-result '/^(thm YzResult$/,$s/inputA inputT inputU after move/inputV inputT inputU after move/' YzResult
mutate binderproof-stable '/^(thm YzResult$/,$s/stable y liveY tagY after move/stable x liveX tagX after move/' YzResult
mutate binderproof-domains '/^(thm YzResult$/,$s/h x y i/h y x i/' YzResult
mutate binderproof-pair '/^(thm YzCompared$/,$s/h x y b B j a H m v/h y x b B j a H m v/' YzCompared
mutate binderproof-actual '/^(thm YzCompared$/,$s/rec tries a v depth H m G n/rec tries a v depth h b G n/' YzCompared
mutate binderproof-head '/^(thm YzCompared$/,$s/redX redY congr/redY redX congr/' YzCompared
mutate binderproof-advance '/^(thm YzAdvance$/,$s/head rec tries x y depth H m G n/head rec tries x y depth h b G n/' YzAdvance
mutate binderproof-invoke '/^(thm YzAdvance$/,$s/valid nat one two branch/valid nat two one branch/' YzAdvance
mutate binderproof-prefix '/^(thm YzAdvance$/,$s/ready move/ready compare/' YzAdvance
mutate binderproof-equal '/^(thm YzEquality$/,$s/TxTries McYes x y BiZ/TxTries McNo x y BiZ/' YzEquality
mutate binderproof-zero '/^(thm YzEquality$/,$s/check x y BiZ h b G n/check x y Pk1 h b G n/' YzEquality
mutate binderproof-induct '/^(thm YzEquality$/,$s/bodyKey alloc free quote names weak/bodyKey alloc free quote names valid/' YzEquality
mutate binderproof-syntax '/^(thm YzSound$/,$s/pi syntax lam lambda bodyKey/pi lambda lam syntax bodyKey/' YzSound
mutate binderproof-invariant '/^(thm YzSound$/,$s/bodyKey alloc free read names weak/bodyKey alloc free quote names weak/' YzSound
mutate binderproof-typing '/^(thm YzSound$/,$s/h t E w rank constants input out/h w E t rank constants input out/' YzSound
mutate freshproof-add '/^(thm ZzCode$/,/^  (fn /s/ZzProgram Pk1/ZzProgram Pk2/' ZzCode
mutate freshproof-type '/^(thm ZzCode$/,/^  (fn /s/node k ty h/node ty k h/' ZzCode
mutate freshproof-return '/^(thm ZzCode$/,/^  (fn /s/CxExit G n a/CxExit h n a/' ZzCode
mutate freshproof-room '/^(thm ZzLimit$/,$s/BiUp x room holds/BiUp x max holds/' ZzLimit
mutate freshproof-minus '/^(thm ZzLimit$/,$s/CxSubtract max Pk1 room diff/CxSubtract max Pk1 x diff/' ZzLimit
mutate freshproof-check '/^(thm ZzLimit$/,$s/BiLe x room) sum h b ok tested/BiLe x max) sum h b ok tested/' ZzLimit
mutate freshproof-overflow '/^(thm ZzStored$/,$s/stable h ready fits link/stable h ready ready link/' ZzStored
mutate freshproof-view '/^(thm ZzStored$/,$s/(move Q start)/start/' ZzStored
mutate freshproof-read '/^(thm ZzStored$/,$s/CxReadNow pick h slot v mux/CxReadNow pick h slot (h slot) mux/' ZzStored
mutate freshproof-loose '/^(thm ZzBound$/,$s/BiUp f n/BiUp l n/' ZzBound
mutate freshproof-maximum '/^(thm ZzBound$/,$s/BiMaxBound u v g n free/BiMaxBound u v g n loose/' ZzBound
mutate freshproof-left '/^(thm ZzBound$/,$s/inl (P x) (P y)/inr (P x) (P y)/' ZzBound
mutate freshproof-right '/^(thm ZzBound$/,$s/inr (P x) (P y)/inl (P x) (P y)/' ZzBound
mutate freshproof-field '/^(thm ZzOlder$/,$s/(idx (F (BiS q))) n/(idx (F q)) n/' ZzOlder
mutate freshproof-old '/^(thm ZzOlder$/,/^  (fn /s/idx (h (addr h (BiS (FgThird (idx t))))/idx (h (addr h (FgThird (idx t)))/' ZzOlder
mutate freshproof-free '/^(thm ZzOlder$/,$s/free h t ready seen/free h t ready ready/' ZzOlder
mutate freshproof-serial '/^(thm ZzStep$/,/^  (fn /s/(let serial (BiS old)/(let serial old/' ZzStep
mutate freshproof-budget '/^(thm ZzStep$/,/^  (fn /s/node k v ty H b G n a/node k v ty H n G b a/' ZzStep
mutate freshproof-reread '/^(thm ZzStep$/,$s/ret (node k (H slot) ty H b)/ret (node k (h slot) ty H b)/' ZzStep
mutate freshproof-scalar '/^(thm ZzPointers$/,$s/McBack (McL k) McZero l/McBack (McL k) f l/' ZzPointers
mutate freshproof-pointer '/^(thm ZzPointers$/,$s/McBack (McR k) y r/McBack (McR k) f r/' ZzPointers
mutate freshproof-third '/^(thm ZzPointers$/,$s/McBack (McB k) McZero b/McBack (McB k) McZero l/' ZzPointers
mutate freshproof-table '/^(thm ZzRoute$/,$s/S A v U B table bound/S B v U A table bound/' ZzRoute
mutate freshproof-decode '/^(thm ZzRoute$/,$s/at Pk3 f y S v U/at Pk3 y f S v U/' ZzRoute
mutate freshproof-tag '/^(thm ZzRoute$/,/^  (fn /s/at L h Pk3 f y (view F) A/at L h Pk10 f y (view F) A/' ZzRoute
mutate freshproof-older '/^(thm ZzNode$/,$s/older S f y reserved liveY/older S y f reserved liveY/' ZzNode
mutate freshproof-zero '/^(thm ZzNode$/,$s/older S f y reserved liveY/older S f y liveY reserved/' ZzNode
mutate freshproof-hit '/^(thm ZzNode$/,$s/RwNodeHit m key S k f y/RwNodeHit m key S k y f/' ZzNode
mutate freshproof-insert '/^(thm ZzNode$/,$s/size safe start end pre post/size safe start end post pre/' ZzNode
mutate freshproof-permit '/^(thm ZzObserved$/,$s/valid (allow F f y)/valid (allow G f y)/' ZzObserved
mutate freshproof-eligible '/^(thm ZzObserved$/,$s/valid (allow F f y)/valid (allow F y y)/' ZzObserved
mutate freshproof-post '/^(thm ZzObserved$/,$s/give after path live row post/give after path live row table/' ZzObserved
mutate freshproof-path '/^(thm ZzPreserve$/,$s/(MmBasis D) KNil d S T path/(MmBasis D) KNil d T S path/' ZzPreserve
mutate freshproof-keep '/^(thm ZzPreserve$/,$s/(McKeep S T prefix t live)/live/' ZzPreserve
mutate freshproof-stable '/^(thm ZzPreserve$/,$s/(stable h H before after prefix t seen)/(BiId (tree h t))/' ZzPreserve
mutate freshproof-index '/^(thm ZzLocal$/,/^  (fn /s/BiV serial/BiV (idx ty)/' ZzLocal
mutate freshproof-syntax '/^(thm ZzLocal$/,$s/syntax (word serial) ty/syntax ty (word serial)/' ZzLocal
mutate freshproof-variable '/^(thm ZzLocal$/,$s/leaf G a (word serial) ty/leaf G a ty (word serial)/' ZzLocal
mutate freshproof-unsafe '/^(thm ZzPermitCall$/,$s/use h ready seen fits/use H ready seen fits/' ZzPermitCall
mutate freshproof-carry '/^(thm ZzPermitCall$/,$s/MmAfter D KNil d (view h) (view H)/MmAfter D KNil d (view H) (view h)/' ZzPermitCall
mutate freshproof-allowed '/^(thm ZzPermitCall$/,/^  (fn /s/max pick slot H v ty/max pick slot h v ty/' ZzPermitCall
mutate freshproof-range '/^(thm ZzNodeCall$/,$s/BiUp serial max fits/BiUp max serial fits/' ZzNodeCall
mutate freshproof-reorder '/^(thm ZzNodeCall$/,$s/buckets permit v ty H b G n a/buckets permit ty v H b G n a/' ZzNodeCall
mutate freshproof-compose '/^(thm ZzNodeCall$/,$s/h H G step link/h H G link step/' ZzNodeCall
mutate freshproof-counter '/^(thm ZzFresh$/,$s/counter h ready R/counter G ready R/' ZzFresh
mutate freshproof-incoming '/^(thm ZzFresh$/,$s/idx addr h old free/idx addr G old free/' ZzFresh
mutate freshproof-strict '/^(thm ZzFresh$/,$s/give serial link local/give old link local/' ZzFresh
mutate freshproof-witness '/^(thm ZzSound$/,$s/mux slotLaw counter free/mux slotLaw counter read/' ZzSound
mutate freshproof-body '/^(thm ZzSound$/,$s/bodyKey free read names/bodyKey free read free/' ZzSound
mutate freshproof-inference '/^(thm ZzSound$/,/^  (fn /s/MrInf D KNil term ty/MrInf D KNil ty term/' ZzSound
mutate arenahistory-peel '/^(thm ZaPeel$/,$s/inl (hit x) (hit y)/inr (hit x) (hit y)/' ZaPeel
mutate arenahistory-edge '/^(thm ZaPeel$/,$s/inr (P x) (P y)/inl (P x) (P y)/' ZaPeel
mutate arenahistory-atom '/^(thm ZaAtom$/,$s/atom a path (BiLe i n)/atom a path (BiLe n i)/' ZaAtom
mutate arenahistory-index '/^(thm ZaBound$/,$s/idx j path (BiLe i n)/idx n path (BiLe i n)/' ZaBound
mutate arenahistory-local '/^(thm ZaLocal$/,$s/var n path (BiLe i) (BiSelf i)/var n path (BiLe i) (BiSelf n)/' ZaLocal
mutate arenahistory-fork '/^(thm ZaFork$/,$s/(first i) (second i)/(first i) (first i)/' ZaFork
mutate arenahistory-last '/^(thm ZaTick$/,$s/(BiUp i max fits)/fits/' ZaTick
mutate arenahistory-read '/^(thm ZaTick$/,$s/CxReadNow pick h slot v mux/CxReadNow pick h slot (h slot) mux/' ZaTick
mutate arenahistory-trans '/^(thm ZaAdvance$/,$s/BiTrans k i j/BiTrans k j i/' ZaAdvance
mutate arenahistory-which '/^(thm ZaAdvance$/,$s/rows t seen k occurs/rows t seen i occurs/' ZaAdvance
mutate arenahistory-prefix '/^(thm ZaOld$/,$s/McKeyKeep S T prefix/McKeyKeep T S prefix/' ZaOld
mutate arenahistory-before '/^(thm ZaOld$/,$s/rows t old/rows t seen/' ZaOld
mutate arenahistory-added '/^(thm ZaAppend$/,$s/eq bound new seen/eq bound new made/' ZaAppend
mutate arenahistory-domain '/^(thm ZaAppend$/,$s/domain t live/domain a live/' ZaAppend
mutate arenahistory-same '/^(thm ZaKeep$/,$s/same t (left/same t (right/' ZaKeep
mutate arenahistory-stable '/^(thm ZaKeep$/,$s/ZaOld view safe tree h H n stable ready after/ZaOld view safe tree H h n stable after ready/' ZaKeep
mutate arenahistory-tick '/^(thm ZaIncrement$/,$s/ZaTick word idx max pick slot h/ZaTick word idx max pick slot A/' ZaIncrement
mutate arenahistory-advance '/^(thm ZaIncrement$/,$s/ZaAdvance view tree h i next/ZaAdvance view tree A i next/' ZaIncrement
mutate arenahistory-seen '/^(thm ZaIncrement$/,$s/preserved t before/preserved t seen/' ZaIncrement
mutate arenahistory-bound '/^(thm ZaLeaf$/,$s/ZaBound keys (idx x) (idx v)/ZaBound keys (idx x) (idx x)/' ZaLeaf
mutate arenahistory-name '/^(thm ZaLeaf$/,$s/vars H a i after seen local/vars H a (idx v) after seen local/' ZaLeaf
mutate arenahistory-serial '/^(thm ZaLeaf$/,$s/ZzLocals term (idx w)/ZzLocals term (idx x)/' ZaLeaf
mutate arenahistory-field '/^(thm ZaBorn$/,$s/addr H a (h slot)/addr H a (H slot)/' ZaBorn
mutate arenahistory-operand '/^(thm ZaBorn$/,$s/prior y second rightOld/prior x first leftOld/' ZaBorn
mutate arenahistory-child '/^(thm ZaBorn$/,$s/prior x first leftOld/prior x first rightOld/' ZaBorn
mutate arenahistory-blank '/^(thm ZaStart$/,/^  (fn /s/McSyntax (McRow S McZero)/McSyntax (McRow S (h slot))/' ZaStart
mutate arenahistory-initial '/^(thm ZaStart$/,$s/zero BiNat (BiSelf BiZ)/zero BiNat (BiSelf n)/' ZaStart
mutate arenahistory-unchanged '/^(thm ZaSame$/,$s/unchanged out/unchanged (fn w MsWord (out (h slot)))/' ZaSame
mutate arenahistory-retained '/^(thm ZaSame$/,$s/prefix same rows/prefix same old/' ZaSame
mutate arenahistory-origin '/^(thm ZaInsert$/,$s/after fresh rows (args seen)/after fresh rows (args ready)/' ZaInsert
mutate arenahistory-write '/^(thm ZaInsert$/,$s/ZaAppend view safe tree h H/ZaAppend view safe tree H h/' ZaInsert
mutate arenahistory-base '/^(thm ZaHistoryBound$/,$s/ZaStart view tree idx slot/ZaStart view tree idx BiZ/' ZaHistoryBound
mutate arenahistory-limit '/^(thm ZaHistoryBound$/,$s/ZaIncrement view safe tree word idx max/ZaIncrement view safe tree word idx slot/' ZaHistoryBound
mutate arenahistory-tree '/^(thm ZaHistoryBound$/,$s/stable vars layout/stable layout vars/' ZaHistoryBound
mutate arenahistory-trail '/^(thm ZaCounter$/,$s/history G after/history G/' ZaCounter
mutate arenahistory-shape '/^(thm ZaCounter$/,$s/stable vars layout/stable vars vars/' ZaCounter
mutate arenahistory-evidence '/^(thm ZaSound$/,$s/mux slotLaw range history/mux slotLaw range vars/' ZaSound
mutate arenahistory-result '/^(thm ZaSound$/,/^  (fn /s/KxHas D KNil term ty/KxHas D KNil ty term/' ZaSound
mutate arenahistory-semantic '/^(thm ZaSound$/,/^  (fn /s/KsMember L term ty/KsMember L ty term/' ZaSound
mutate physicalhistory-column '/^(thm ZbInit$/,$s/(clear Pk2 l2)/(clear Pk1 l1)/' ZbInit
mutate physicalhistory-scalar '/^(thm ZbInit$/,$s/McBack (h slot) McZero scalar/McBack McZero (h slot) scalar/' ZbInit
mutate physicalhistory-reserved '/^(thm ZbInit$/,$s/only t present/only McZero live/' ZbInit
mutate physicalhistory-offset '/^(thm ZbLinks$/,/^  (fn /s/Rw7 (view h)/Rw6 (view h)/' ZbLinks
mutate physicalhistory-frame '/^(thm ZbLinks$/,$s/frame h ready goal/frame h goal ready/' ZbLinks
mutate physicalhistory-same '/^(thm ZbHit$/,$s/same goal/same (fn V MsState (goal S))/' ZbHit
mutate physicalhistory-keep '/^(thm ZbHit$/,$s/McPrefix S S/McPrefix S T/' ZbHit
mutate physicalhistory-edit '/^(thm ZbEdit$/,$s/EzEdited m key S T edit/EzEdited m key T S edit/' ZbEdit
mutate physicalhistory-domain '/^(thm ZbEdit$/,$s/pair (McPrefix S T) domain prefix/pair (McPrefix S T) domain rest/' ZbEdit
mutate physicalhistory-bucket '/^(thm ZbNode$/,$s/L q i x y S A t U B table/L i q x y S A t U B table/' ZbNode
mutate physicalhistory-table '/^(thm ZbNode$/,$s/L q i x y S A t U B table/L q i x y S B t U A table/' ZbNode
mutate physicalhistory-push '/^(thm ZbNode$/,$s/k x y l f p insert R/k y x l f p insert R/' ZbNode
mutate physicalhistory-link '/^(thm ZbNode$/,$s/RwWritten m S V z (row l f p)/RwWritten m S V z (row l f x)/' ZbNode
mutate physicalhistory-order '/^(thm ZbColumns$/,$s/(get i b0) (get j b1)/(get j b1) (get i b0)/' ZbColumns
mutate physicalhistory-last '/^(thm ZbColumns$/,$s/get k b2/get j b1/' ZbColumns
mutate physicalhistory-position '/^(thm ZbColumns$/,$s/NwNextCol at n Pk1 j cols q1/NwNextCol at n BiZ j cols q1/' ZbColumns
mutate physicalhistory-kind '/^(thm ZbRead$/,$s/McBack tag (r Rw0)/McBack tag (r Rw1)/' ZbRead
mutate physicalhistory-first '/^(thm ZbRead$/,$s/McBack first (r Rw1)/McBack second (r Rw1)/' ZbRead
mutate physicalhistory-second '/^(thm ZbRead$/,$s/McBack second (r Rw2)/McBack second (r Rw0)/' ZbRead
mutate physicalhistory-limit '/^(thm ZbTick$/,$s/ZzLimit inj sep max old/ZzLimit inj sep old max/' ZbTick
mutate physicalhistory-exit '/^(thm ZbTick$/,$s/z MsWord (P U)/z MsWord (P h)/' ZbTick
mutate physicalhistory-step '/^(thm ZbTick$/,$s/tick h ready bound before/tick H ready bound before/' ZbTick
mutate physicalhistory-hit '/^(thm ZbAction$/,$s/ZbHit view slot h H/ZbHit view slot H h/' ZbAction
mutate physicalhistory-added '/^(thm ZbAction$/,$s/slot h H t k x y l f p/slot h H t k y x l f p/' ZbAction
mutate physicalhistory-live '/^(thm ZbAction$/,$s/left (McLive U t)/left (McLive S t)/' ZbAction
mutate physicalhistory-fill '/^(thm ZbHistory$/,$s/bc bn B dc dn D nat setup/dc dn D bc bn B nat setup/' ZbHistory
mutate physicalhistory-inert '/^(thm ZbHistory$/,$s/empty fits blank/empty fits live/' ZbHistory
mutate physicalhistory-transition '/^(thm ZbHistory$/,$s/v P tick/v P idle/' ZbHistory
mutate physicalhistory-prefix '/^(thm ZbPrefixOk$/,$s/CxOkAdd max old Pk1 room j stop h b exit/CxOkAdd max old Pk1 room j stop h n exit/' ZbPrefixOk
mutate physicalhistory-reload '/^(thm ZbPrefixOk$/,$s/(P H b (H slot))/(P H b (h slot))/' ZbPrefixOk
mutate physicalhistory-successor '/^(thm ZbPrefixOk$/,$s/IlMinusOne inj sep old j sum/IlMinusOne inj sep j old sum/' ZbPrefixOk
mutate physicalhistory-zero '/^(thm ZbZero$/,/^  (fn /s/BiEq (idx (word BiZ)) BiZ/BiEq (idx (word BiZ)) Pk1/' ZbZero
mutate physicalhistory-counter '/^(thm ZbZero$/,$s/fits (JwFits word idx BiZ)/fits (JwFits word idx Pk1)/' ZbZero
mutate physicalhistory-mid '/^(thm ZbExtend$/,$s/tick h b H b (H slot)/tick h b G b (H slot)/' ZbExtend
mutate physicalhistory-budget '/^(thm ZbExtend$/,$s/tick h b H b (H slot)/tick h b H n (H slot)/' ZbExtend
mutate physicalhistory-prior '/^(thm ZbExtend$/,$s/old P init memo tick ask/old P init memo ask tick/' ZbExtend
mutate physicalhistory-safe '/^(thm ZbSound$/,$s/physical H after/physical h after/' ZbSound
mutate physicalhistory-use '/^(thm ZbSound$/,$s/slotLaw vars history/slotLaw vars physical/' ZbSound
mutate physicalhistory-meaning '/^(thm ZbSound$/,/^  (fn /s/KsMember L term ty/KsMember L term term/' ZbSound
mutate bucketproof-charge '/^(thm ZcCharged$/,/^(/s/give c fits/give b fits/' ZcCharged
mutate bucketproof-empty '/^(thm ZcEmpty$/,/^(/s/nonzero (BiRefl BiZ)/nonzero (BiRefl Pk1)/' ZcEmpty
mutate bucketproof-pay '/^(thm ZcPay$/,/^(/s/(BiUp BiZ c nat)/nat/' ZcPay
mutate bucketproof-pay-old '/^(def ZcCharge /,/^(/s/CxPay c body/CxPay b body/' ZcCharged
mutate bucketproof-product '/^(def ZcTimes /,/^(/s/(CxCheck (BiLe x q) product)/(CxCheck (BiLe q x) product)/' ZcProduct
mutate bucketproof-divisor '/^(def ZcRem /,/^(/s/(CxCheck (BiNe y BiZ)/(CxCheck (BiNe x BiZ)/' ZcModulo
mutate bucketproof-quotient '/^(thm ZcModulo$/,/^(/s/give q r proof lt next/give r q proof lt next/' ZcModulo
mutate bucketproof-mod-zero '/^(thm ZcModZero$/,/^(/s/nz (BiRefl BiZ)/nz (BiRefl x)/' ZcModZero
mutate bucketproof-times-zero '/^(thm ZcTimesZero$/,/^(/s/CxOkCalc ZcMul x BiZ BiZ/CxOkCalc ZcMul x BiZ x/' ZcTimesZero
mutate bucketproof-unit '/^(thm ZcOne$/,/^(/s/step BiZ BiZ x base plus/step BiZ x x base plus/' ZcOne
mutate bucketproof-unit-rem '/^(thm ZcUnit$/,/^(/s/give BiZ (right/give max (right/' ZcUnit
mutate bucketproof-sum '/^(thm ZcFolded$/,/^(/s/use m q r mul div sum/use m r q mul div sum/' ZcFolded
mutate bucketproof-multiply '/^(thm ZcFolded$/,/^(/s/ZcProduct max i a rem/ZcProduct max a i rem/' ZcFolded
mutate bucketproof-remainder '/^(thm ZcFolded$/,/^(/s/ZcModulo max x L/ZcModulo max i L/' ZcFolded
mutate bucketproof-factor '/^(def ZcIndex /,/^(/s/ZcFold max e L u y/ZcFold max a L u y/' ZcIndexed
mutate bucketproof-operand '/^(def ZcProgram /,/^(/s/idx (ZcThird k x y)/idx (ZcThird k y x)/' ZcCode
mutate bucketproof-final '/^(def ZcIndex /,/^(/s/ZcRem max v L next/ZcRem max u L next/' ZcIndexed
mutate bucketproof-dividend '/^(thm ZcIndexed$/,/^(/s/ZcModulo max v L/ZcModulo max u L/' ZcIndexed
mutate bucketproof-position '/^(thm ZcIndexed$/,/^(/s/give q/give d/' ZcIndexed
mutate bucketproof-two-folds '/^(thm ZcIndexed$/,/^(/s/use u v d first second/use v u d first second/' ZcIndexed
mutate bucketproof-carry '/^(thm ZcCarry$/,/^(/s/McBack (B i) (A i)/McBack (A i) (B i)/' ZcCarry
mutate bucketproof-old-head '/^(thm ZcCarry$/,/^(/s/table i lt/table L lt/' ZcCarry
mutate bucketproof-init-length '/^(thm ZcInitial$/,/^(/s/(BiSym bn L count (BiLt j) lt)/lt/' ZcInitial
mutate bucketproof-init-buffer '/^(thm ZcInitial$/,/^(/s/(fn j BiI (word (B j))) A/(fn j BiI (word (D j))) A/' ZcInitial
mutate bucketproof-init-fill '/^(thm ZcInitial$/,/^(/s/word S buckets zero/word S data zero/' ZcInitial
mutate bucketproof-tick '/^(thm ZcTick$/,/^(/s/CxReadOther pick F slot z (ptr j)/CxReadOther pick F slot z slot/' ZcTick
mutate bucketproof-tick-slot '/^(thm ZcTick$/,/^(/s/separate j lt/separate slot lt/' ZcTick
mutate bucketproof-publish '/^(thm ZcPublish$/,/^(/s/HxPut inj sep pick ptr M/HxPut inj sep pick ptr h/' ZcPublish
mutate bucketproof-other '/^(thm ZcPublish$/,/^(/s/(rest j lt other) (same j lt)/(rest j lt other) (same q bound)/' ZcPublish
mutate bucketproof-return '/^(def ZcWrite /,/^(/s/CxSet pick ptr q z (CxSome z)/CxSet pick ptr q z (CxSome McZero)/' ZcPublish
mutate bucketproof-bounds '/^(def ZcLookup /,/^(/s/(CxCheck (BiLt q L) (ZcSearch/(CxCheck (BiLt L q) (ZcSearch/' ZcInRange
mutate bucketproof-stage '/^(thm ZcLooked$/,/^(/s/ZcPublish inj sep ptr pick L q h M/ZcPublish inj sep ptr pick L q M h/' ZcLooked
mutate bucketproof-new-head '/^(thm ZcLooked$/,/^(/s/l f (FbAt ptr H) push store/l f (FbAt ptr M) push store/' ZcLooked
mutate bucketproof-write '/^(def ZcSearch /,/^(/s/ZcWrite ptr pick L q z M b ok no trap/ZcWrite ptr pick L q z h b ok no trap/' ZcLooked
mutate bucketproof-hit '/^(thm ZcLooked$/,/^(/s/take z found/take v found/' ZcLooked
mutate bucketproof-hit-heap '/^(thm ZcLooked$/,/^(/s/resume h z ret/resume G z ret/' ZcLooked
mutate bucketproof-cost '/^(thm ZcLooked$/,/^(/s/(BiRefl b) proof/(BiRefl c) proof/' ZcLooked
mutate bucketproof-debit '/^(thm ZcExec$/,/^(/s/BiEq (BiS r) b/BiEq (BiS r) c/' ZcExec
mutate bucketproof-lookup '/^(thm ZcExec$/,/^(/s/i x y q h j G c v/i x y q h b G c v/' ZcExec
mutate bucketproof-exec-slot '/^(thm ZcExec$/,/^(/s/give q bound/give i bound/' ZcExec
mutate bucketproof-local '/^(thm ZcTraces$/,/^(/s/join Pk3 f y/join Pk10 f y/' ZcTraces
mutate bucketproof-operands '/^(thm ZcTraces$/,/^(/s/liveF liveY run/liveY liveF run/' ZcTraces
mutate bucketproof-tables '/^(thm ZcTraces$/,/^(/s/tables F ready/tables G ready/' ZcTraces
mutate bucketproof-invoke '/^(thm ZcInvocations$/,/^(/s/give q lt step/give i lt step/' ZcInvocations
mutate bucketproof-invoke-bounds '/^(thm ZcInvocations$/,/^(/s/i x y h b G c v mux nat/i x y h c G b v mux nat/' ZcInvocations
mutate bucketproof-buffer '/^(thm ZcHistory$/,/^(/s/L max bc bn B dc dn D (FbAt ptr h)/L max bc bn D dc dn B (FbAt ptr h)/' ZcHistory
mutate bucketproof-history-slot '/^(thm ZcHistory$/,/^(/s/slot ptr L h b G c v/slot ptr L G b h c v/' ZcHistory
mutate bucketproof-edit '/^(thm ZcHistory$/,/^(/s/ExRetain (DzMemory raw idx) key (view h) (view G)/ExRetain (DzMemory raw idx) key (view G) (view h)/' ZcHistory
mutate bucketproof-predecessor '/^(thm ZcHistory$/,/^(/s/ask h G L q i x y A v B/ask h G L q i x y B v A/' ZcHistory
mutate bucketproof-preserve '/^(thm ZcHistory$/,/^(/s/(FbAt ptr h) (FbAt ptr G) same/(FbAt ptr G) (FbAt ptr h) same/' ZcHistory
mutate bucketproof-route '/^(thm ZcHistory$/,/^(/s/L q i x y (view h) A v (view G) B/L q i y x (view h) A v (view G) B/' ZcHistory
mutate bucketproof-history-call '/^(thm ZcHistory$/,/^(/s/calls i x y h b G c v made/calls i x y h c G b v made/' ZcHistory
mutate bucketproof-sound-calls '/^(thm ZcSound$/,/^(/s/project i x y F j G m v made/project i y x F j G m v made/' ZcSound
mutate bucketproof-sound-limit '/^(thm ZcSound$/,/^(/s/ZcInvocations inj sep raw key flag word idx at view max alpha beta/ZcInvocations inj sep raw key flag word idx at view max beta alpha/' ZcSound
mutate bucketproof-sound-history '/^(thm ZcSound$/,/^(/s/node F mux count separate/node F mux count (fn j BiI (separate limit))/' ZcSound
mutate bucketproof-sound-tables '/^(thm ZcSound$/,/^(/s/headsOK calls post/prior calls post/' ZcSound
mutate commondecoder-start '/^(thm ZdStart$/,/^(/s/base d built/base (DzLift d) built/' ZdStart
mutate commondecoder-step '/^(thm ZdStep$/,/^(/s/step n d (dep/step BiZ d (dep/' ZdStep
mutate commondecoder-built '/^(thm ZdBuilt$/,/^(/s/fn i BiI DzMore/fn i BiI ZdStart/' ZdBuilt
mutate commondecoder-exists '/^(thm ZdExists$/,/^(/s/give (DzLift e) (ZdStep i e dep)/give e (ZdStep i e dep)/' ZdExists
mutate commondecoder-peel '/^(thm ZdPeel$/,/^(/s/inj i n eq/inj n i eq/' ZdPeel
mutate commondecoder-pad '/^(thm ZdPad$/,/^(/s/ZdStart (DzLift e) (DzMore e built)/ZdStart e built/' ZdPad
mutate commondecoder-weaken '/^(thm ZdWeaken$/,/^(/s/(ZdDepth n) (ZdPad n)/(ZdDepth n) (ZdStep n)/' ZdWeaken
mutate commondecoder-seed '/^(thm ZdSeed$/,/^(/s/DzMore e built/DzMore e DzBegin/' ZdSeed
mutate commondecoder-seed-base '/^(thm ZdSeed$/,/^(/s/closed zero read stay/closed zero base stay/' ZdSeed
mutate commondecoder-next '/^(thm ZdNext$/,/^(/s/ZdWeaken inj sep (BiS i) j/ZdWeaken inj sep i j/' ZdNext
mutate commondecoder-peel-index '/^(thm ZdNext$/,/^(/s/ZdPeel inj sep i d enough/ZdPeel inj sep j d enough/' ZdNext
mutate commondecoder-advance '/^(thm ZdNext$/,/^(/s/DzAdvance e S U/DzAdvance e U S/' ZdNext
mutate commondecoder-grow-live '/^(thm ZdGrows$/,/^(/s/(new a) live/(old a) live/' ZdGrows
mutate commondecoder-grow-less '/^(thm ZdGrows$/,/^(/s/(BiTrans (BiS k) j i lt le)/lt/' ZdGrows
mutate commondecoder-old-layout '/^(thm ZdSame$/,/^(/s/(McKeep S U prefix t live)/live/' ZdSame
mutate commondecoder-reverse '/^(thm ZdSame$/,/^(/s/(reverse t (mpr (McLive U t) before (layout t) witness))/(mpr (McLive U t) before (layout t) witness)/' ZdSame
mutate commondecoder-rewrite '/^(thm ZdUpdate$/,/^(/s/DzRewrite d S U/DzRewrite d U S/' ZdUpdate
mutate commondecoder-prefix '/^(thm ZdUpdate$/,/^(/s/ZdSame S U addr n/ZdSame U S addr n/' ZdUpdate
mutate commondecoder-new-count '/^(thm ZdGrow$/,/^(/s/ZdNext inj sep S U i j/ZdNext inj sep S U j i/' ZdGrow
mutate commondecoder-old-count '/^(thm ZdGrow$/,/^(/s/old i count layout/old j count layout/' ZdGrow
mutate commondecoder-frame-zero '/^(thm ZdFrame$/,/^(/s/zero closed)/closed zero)/' ZdFrame
mutate commondecoder-frame-base '/^(thm ZdFrame$/,/^(/s/word at n F S rep/word at n h S rep/' ZdFrame
mutate commondecoder-tick '/^(thm ZdTick$/,/^(/s/stable h ready fits/stable H ready fits/' ZdTick
mutate commondecoder-tick-keys '/^(thm ZdTick$/,/^(/s/left keep trees/right keep trees/' ZdTick
mutate commondecoder-reverse-live '/^(thm ZdIdle$/,/^(/s/(McKeep S U prefix t) (reverse t)/(reverse t) (McKeep S U prefix t)/' ZdIdle
mutate commondecoder-moved '/^(thm ZdMoves$/,/^(/s/ZdUpdate (FvAddr word at) S U/ZdUpdate (FvAddr word at) U S/' ZdMoves
mutate commondecoder-insert '/^(thm ZdMoves$/,/^(/s/S (view G) n a count/S (view h) n a count/' ZdMoves
mutate commondecoder-header '/^(thm ZdHistory$/,/^(/s/empty layout fields live inert top/empty layout fields live inert empty/' ZdHistory
mutate commondecoder-initial '/^(thm ZdHistory$/,/^(/s/key word (view h) max dc dn D/key word (view h) max bc bn B/' ZdHistory
mutate commondecoder-action '/^(thm ZdHistory$/,/^(/s/h G L q i x y A t B stride/h G L i q x y A t B stride/' ZdHistory
mutate commondecoder-stride '/^(thm ZdRows$/,/^(/s/(BiUp i (at i BiZ) prev)/prev/' ZdRows
mutate commondecoder-word-range '/^(thm ZdBound$/,/^(/s/range cap inside/range max inside/' ZdBound
mutate commondecoder-word-max '/^(thm ZdBound$/,/^(/s/limit (word cap)/limit (word max)/' ZdBound
mutate commondecoder-capacity '/^(thm ZdBound$/,/^(/s/ZdRows at n stride count/BiSelf n/' ZdBound
mutate commondecoder-uniform '/^(thm ZdUniform$/,/^(/s/ZdWeaken inj sep n (BiS max)/ZdWeaken inj sep n max/' ZdUniform
mutate commondecoder-uniform-limit '/^(thm ZdUniform$/,/^(/s/n max stride count nat bound/n n stride count nat bound/' ZdUniform
mutate commondecoder-choose '/^(thm ZdFamily$/,/^(/s/give d (ZdBuilt/give DzBase (ZdBuilt/' ZdFamily
mutate commondecoder-depth '/^(thm ZdFamily$/,/^(/s/ZdExists (BiS max)/ZdExists max/' ZdFamily
mutate commondecoder-post '/^(thm ZdPost$/,/^(/s/(all G ready)/(all G (all G ready))/' ZdPost
mutate commondecoder-post-reuse '/^(thm ZdPost$/,/^(/s/join G (call x y/join F (call x y/' ZdPost
mutate commondecoder-post-local '/^(thm ZdPost$/,/^(/s/serial x y F j G m v/serial y x F j G m v/' ZdPost
mutate commondecoder-bound '/^(thm ZdSound$/,/^(/s/slotLaw number bound prior/slotLaw count bound prior/' ZdSound
mutate commondecoder-lift '/^(thm ZdSound$/,/^(/s/conditions d built decode/conditions (DzLift d) built decode/' ZdSound
mutate commondecoder-heap '/^(thm ZdSound$/,/^(/s/give d built decode/give d built (fn H RwAddr (decode h))/' ZdSound
mutate commondecoder-term '/^(thm ZdSound$/,/^(/s/g slot limit ptr alpha beta t depth h b E r w/g slot limit ptr alpha beta w depth h b E r t/' ZdSound
mutate commondecoder-return '/^(thm ZdSound$/,/^(/s/decode guard)/decode input)/' ZdSound
mutate binaryallocation-decision '/^(thm ZeDecision$/,/^(/s/back v))))/back k))))/' ZeDecision
mutate binaryallocation-roundtrip '/^(thm ZeDecision$/,/^(/s/BiRefl (idx k)/BiRefl (idx v)/' ZeDecision
mutate binaryallocation-cases '/^(thm ZeCases$/,/^(/s/hit P h8/hit P h9/' ZeCases
mutate binaryallocation-last '/^(thm ZeCases$/,/^(/s/n10 n11/n11 n10/' ZeCases
mutate binaryallocation-code '/^(thm ZeKeys$/,/^(/s/KPi pi (syntax x y)/KPi pi (syntax y x)/' ZeKeys
mutate binaryallocation-let '/^(thm ZeKeys$/,/^(/s/KLet letcode/KLet lam/' ZeKeys
mutate binaryallocation-pair '/^(thm ZeKeys$/,/^(/s/first second zero/second first zero/' ZeKeys
mutate binaryallocation-fork '/^(thm ZeFork$/,/^(/s/layout H t ready/layout H u ready/' ZeFork
mutate binaryallocation-flat '/^(thm ZeFork$/,/^(/s/tag clause children s bin flat/tag clause children s flat bin/' ZeFork
mutate binaryallocation-children '/^(thm ZeFork$/,/^(/s/rightEq (shape k s u)/leftEq (shape k s u)/' ZeFork
mutate binaryallocation-gate '/^(thm ZeGate$/,/^(/s/ExSearch raw idx S k x y p z scan/ExSearch raw idx S k y x p z scan/' ZeGate
mutate binaryallocation-terminal '/^(thm ZeGate$/,/^(/s/(probe (m S b))/(probe (m S a))/' ZeGate
mutate binaryallocation-written '/^(thm ZeGate$/,/^(/s/RwWritten m S V z r write/RwWritten m S V p r write/' ZeGate
mutate binaryallocation-gate-hit '/^(thm ZeGate$/,/^(/s/let p (A q)/let p (A i)/' ZeGate
mutate binaryallocation-found '/^(thm ZeNode$/,/^(/s/EzSearch m S k x y first z walk/EzSearch m S k y x first z walk/' ZeNode
mutate binaryallocation-memo '/^(thm ZeNode$/,/^(/s/d S V decoded edit/d S V read edit/' ZeNode
mutate binaryallocation-pushed '/^(thm ZeNode$/,/^(/s/k x y l f p insert/k x y f l p insert/' ZeNode
mutate binaryallocation-position '/^(thm ZeNode$/,/^(/s/L q i x y S A t U B table/L i q x y S A t U B table/' ZeNode
mutate binaryallocation-tag '/^(thm ZeTree$/,/^(/s/k c0 first/k c1 first/' ZeTree
mutate binaryallocation-child '/^(thm ZeTree$/,/^(/s/y c2 third/y c1 third/' ZeTree
mutate binaryallocation-field '/^(thm ZeTree$/,/^(/s/idx addr code H t k x y s layout/idx addr code H x k x y s layout/' ZeTree
mutate binaryallocation-syntax '/^(thm ZeTransfer$/,/^(/s/row match McSyntax syntax/row match McSyntax (match McSyntax syntax)/' ZeTransfer
mutate binaryallocation-moved '/^(thm ZeTransfer$/,/^(/s/keep y rightIn/keep x rightIn/' ZeTransfer
mutate binaryallocation-old '/^(thm ZeTransfer$/,/^(/s/keep x leftIn/keep y leftIn/' ZeTransfer
mutate binaryallocation-observed '/^(thm ZeTransfer$/,/^(/s/H t k x y s/H t k y x s/' ZeTransfer
mutate binaryallocation-call '/^(thm ZeCall$/,/^(/s/tables h before/tables H after/' ZeCall
mutate binaryallocation-budget '/^(thm ZeCall$/,/^(/s/calls i x y h b H c t made/calls i x y h c H b t made/' ZeCall
mutate binaryallocation-decode '/^(thm ZeCall$/,/^(/s/decode H after/decode h before/' ZeCall
mutate binaryallocation-lookup '/^(thm ZeCall$/,/^(/s/S A t U B call/S B t U A call/' ZeCall
mutate binaryallocation-alloc '/^(thm ZeAlloc$/,/^(/s/guard k x y h b H c t/guard k x y h c H b t/' ZeAlloc
mutate binaryallocation-binary '/^(thm ZeAlloc$/,/^(/s/(idx k) s x y h b H c t/(idx k) s y x h b H c t/' ZeAlloc
mutate binaryallocation-returned '/^(thm ZeAlloc$/,/^(/s/rightTag observe/back t observe/' ZeAlloc
mutate binaryallocation-sound-table '/^(thm ZeSound$/,/^(/s/right (flow F) (table F)/left (flow F) (table F)/' ZeSound
mutate binaryallocation-sound-code '/^(thm ZeSound$/,/^(/s/letcode binding)/letcode lambda)/' ZeSound
mutate binaryallocation-sound-safety '/^(thm ZeSound$/,/^(/s/decode back protected/decode back guard/' ZeSound
mutate binaryallocation-sound-input '/^(thm ZeSound$/,/^(/s/read guard types input/read guard input types/' ZeSound
mutate typememos-column '/^(thm ZfEdit$/,/^(/s/prefix types t v hit/prefix heads t v hit/' ZfEdit
mutate typememos-previous '/^(thm ZfEdit$/,/^(/s/(typed t v) (valid t v)/(typed t v) (typed t v)/' ZfEdit
mutate typememos-extend '/^(thm ZfEdit$/,/^(/s/(McKeep S U prefix v live)/live/' ZfEdit
mutate typememos-clear '/^(thm ZfClear$/,/^(/s/(ZfEdit S U McNone edit/(ZfEdit U S McNone edit/' ZfClear
mutate typememos-clear-target '/^(thm ZfClear$/,/^(/s/(dead (And (McLive S v) (McSyntax (McRow S v))))/(dead (And (McLive U v) (McSyntax (McRow U v))))/' ZfClear
mutate typememos-flag '/^(thm ZfHead$/,/^(/s/(k (And (McLive S b) (McSyntax (McRow S b))) (-> False False) False)/(k (-> False False) (And (McLive S b) (McSyntax (McRow S b))) False)/' ZfHead
mutate typememos-head-arguments '/^(thm ZfHead$/,/^(/s/(ZfEdit S U (McOne McW x y) edit/(ZfEdit S U (McOne McW y x) edit/' ZfHead
mutate typememos-output '/^(thm ZfStore$/,/^(/s/(pair (McLive S y) (McSyntax (McRow S y)) live syntax)/(pair (McLive S x) (McSyntax (McRow S x)) live syntax)/' ZfStore
mutate typememos-cache '/^(thm ZfStore$/,/^(/s/ZfEdit S U (McOne McI x y)/ZfEdit S U (McOne McW x y)/' ZfStore
mutate typememos-position '/^(thm ZfRead$/,/^(/s/let q (FsSix (idx t))/let q (idx t)/' ZfRead
mutate typememos-memo '/^(thm ZfRead$/,/^(/s/RwMemos m Rw5 Rw6/RwMemos m Rw6 Rw5/' ZfRead
mutate typememos-physical '/^(thm ZfRead$/,/^(/s/(row Rw6) z ty saved/(row Rw5) z ty saved/' ZfRead
mutate typememos-pointer '/^(thm ZfRead$/,/^(/s/typed h ready t z/typed h ready z t/' ZfRead
mutate typememos-new '/^(thm ZfNode$/,/^(/s/(ZfClear S V edit typed)/(ZfClear S V blank typed)/' ZfNode
mutate typememos-loose '/^(thm ZfNode$/,/^(/s/k x y l f p insert/k x y f l p insert/' ZfNode
mutate typememos-table '/^(thm ZfRequest$/,/^(/s/(tables h ready)/(tables G after)/' ZfRequest
mutate typememos-fuel '/^(thm ZfRequest$/,/^(/s/calls i x y h b G c v run/calls i x y h c G b v run/' ZfRequest
mutate typememos-bucket '/^(thm ZfRequest$/,/^(/s/at L q i x y S A v U B/at L q i x y S B v U A/' ZfRequest
mutate typememos-fill '/^(thm ZfInitial$/,/^(/s/sep L max bc bn B dc dn D nat/sep L max dc dn D bc bn B nat/' ZfInitial
mutate typememos-data '/^(thm ZfInitial$/,/^(/s/data layout fields live scalar typed/buckets layout fields live scalar typed/' ZfInitial
mutate typememos-sentinel '/^(thm ZfInitial$/,/^(/s/only t source syntax row/only v source syntax row/' ZfInitial
mutate typememos-serial '/^(thm ZfOutside$/,/^(/s/read slot mux serial/read slot mux (table slot bound)/' ZfOutside
mutate typememos-slice '/^(thm ZfOutside$/,/^(/s/read (ptr j) mux/read j mux/' ZfOutside
mutate typememos-range '/^(thm ZfOutside$/,/^(/s/apart h i ready bound/apart h slot ready bound/' ZfOutside
mutate typememos-weak-run '/^(thm ZfWeak$/,/^(/s/size max (idx t) v h b ok run/size max (idx v) v h b ok run/' ZfWeak
mutate typememos-weak-save '/^(thm ZfWeak$/,/^(/s/store links clean/store links zero/' ZfWeak
mutate typememos-weak-cache '/^(thm ZfWeak$/,/^(/s/ZfHead S U t v delta/ZfHead S U v t delta/' ZfWeak
mutate typememos-domain '/^(thm ZfSix$/,/^(/s/(packed G U post)/(packed G U pre)/' ZfSix
mutate typememos-offset '/^(thm ZfSix$/,/^(/s/(FsPlus (idx t))/(FsPlus (idx v))/' ZfSix
mutate typememos-kept '/^(thm ZfSix$/,/^(/s/EzMemo m key S U t v domain old new write/EzMemo m key S U v t domain old new write/' ZfSix
mutate typememos-type-fields '/^(thm ZfSix$/,/^(/s/domain old new before after write/domain old new after before write/' ZfSix
mutate typememos-type-run '/^(thm ZfInfer$/,/^(/s/max pick t v h b ok run/max pick v t h b ok run/' ZfInfer
mutate typememos-result '/^(thm ZfRaw$/,/^(/s/(ZfStore S U t v delta value)/(ZfStore S U t v delta live)/' ZfRaw
mutate typememos-post '/^(thm ZfRaw$/,/^(/s/stride count range before post live store/stride count range post before live store/' ZfRaw
mutate typememos-headroom '/^(thm ZfWrites$/,/^(/s/heads apart ready live syntax value/room apart ready live syntax value/' ZfWrites
mutate typememos-input-heap '/^(thm ZfWrites$/,/^(/s/t v h b G c w mux stride frame room/t v G b h c w mux stride frame room/' ZfWrites
mutate typememos-memory '/^(thm ZfWrites$/,/^(/s/use h G ready/use h h ready/' ZfWrites
mutate typememos-erase '/^(thm ZfErase$/,/^(/s/after scalar same edit prev/after scalar same keep prev/' ZfErase
mutate typememos-erase-output '/^(thm ZfErase$/,/^(/s/memo h G ready after/memo G h ready after/' ZfErase
mutate typememos-empty '/^(thm ZfHistory$/,/^(/s/nat empty fits blank/nat empty fits zero/' ZfHistory
mutate typememos-tick '/^(thm ZfHistory$/,/^(/s/h b G c v P tick/G b h c v P tick/' ZfHistory
mutate typememos-map '/^(thm ZfHistory$/,/^(/s/slot node L ptr stride frame zero calls tables/slot node L ptr stride frame zero tables calls/' ZfHistory
mutate typememos-bind '/^(thm ZfSound$/,/^(/s/stride frame typed/stride frame tables/' ZfSound
mutate typememos-read '/^(thm ZfSound$/,/^(/s/ZfRead D d raw key flag word idx at rows addr view safe/ZfRead D d raw key flag word idx at rows addr view (fn F RwAddr False)/' ZfSound
mutate typememos-trace '/^(thm ZfSound$/,/^(/s/updates (physical F ready)/updates (physical h ready)/' ZfSound
mutate typememos-preimage '/^(thm ZfSound$/,/^(/s/slotLaw calls tables updates/slotLaw calls tables erased/' ZfSound
mutate typememos-reset-slot '/^(thm ZfReset$/,/^(/s/prefix types x y hit/prefix heads x y hit/' ZfReset
mutate typememos-reset-key '/^(thm ZfReset$/,/^(/s/(McWordEq b McZero)) zero/(McWordEq a McZero)) zero/' ZfReset
mutate typememos-reset-inherit '/^(thm ZfReset$/,/^(/s/(McKeyKeep S U prefix y live)/(McKeyKeep S U prefix x live)/' ZfReset
mutate typememos-reset-dest '/^(thm ZfRaw$/,/^(/s/ZfReset S U t v delta/ZfReset S U v t delta/' ZfRaw
mutate typememos-tail-value '/^(thm ZfInfer$/,/^(/s/apart ready live syntax value/apart ready live syntax live/' ZfInfer
mutate typememos-tail-type '/^(thm ZfInfer$/,/^(/s/(McSyntax (McRow (view h) v)) term/(McSyntax (McRow (view h) v)) syntax/' ZfInfer
mutate typememos-additional '/^(thm ZfWrites$/,/^(/s/pick slot L ptr t v h mux/pick slot L ptr v t h mux/' ZfWrites
mutate typememos-row '/^(thm ZfOldRow$/,/^(/s/(all x live)/(all McZero live)/' ZfOldRow
mutate typememos-same-keys '/^(thm ZfStay$/,/^(/s/(old x live)/live/' ZfStay
mutate typememos-added '/^(thm ZfLift$/,/^(/s/(same row added)/added/' ZfLift
mutate typememos-old-value '/^(thm ZfLift$/,/^(/s/ZfOldRow S U prefix all x/ZfOldRow S U prefix all a/' ZfLift
mutate typememos-compact '/^(thm ZfKeys$/,/^(/s/L q i x y S A t U B table/L q i y x S A t U B table/' ZfKeys
mutate typememos-new-row '/^(thm ZfKeys$/,/^(/s/ZfLift S V z term/ZfLift S V t term/' ZfKeys
mutate typememos-accepted '/^(thm ZfKeys$/,/^(/s/fresh hit syntax all/fresh hit blank all/' ZfKeys
mutate typememos-start-data '/^(thm ZfBegin$/,/^(/s/data layout fields live scalar all/data layout fields scalar live all/' ZfBegin
mutate typememos-start-only '/^(thm ZfBegin$/,/^(/s/(only x seen)/(only McZero seen)/' ZfBegin
mutate typememos-idle '/^(thm ZfIdle$/,/^(/s/frame ready after scalar edit/frame after ready scalar edit/' ZfIdle
mutate typememos-old-keys '/^(thm ZfIdle$/,/^(/s/(ZfStay S U)/(ZfStay U S)/' ZfIdle
mutate typememos-issued-key '/^(thm ZfAllocate$/,/^(/s/zero pre links older heads bound op syntax prev/zero pre links older heads bound op older prev/' ZfAllocate
mutate typememos-op '/^(thm ZfAllocate$/,/^(/s/ZfKeys inj sep split raw key flag word idx at L q i x y S A v U B/ZfKeys inj sep split raw key flag word idx at L q i x y S B v U A/' ZfAllocate
mutate typememos-domain-value '/^(thm ZfAdapt$/,/^(/s/prior h prev v value/prior h prev t value/' ZfAdapt
mutate typememos-tail-zero '/^(thm ZfAdapt$/,/^(/s/nz empty term/nz value term/' ZfAdapt
mutate typememos-slot-update '/^(thm ZfAdapt$/,/^(/s/raw known store/raw known value/' ZfAdapt
mutate typememos-safety '/^(thm ZfChanged$/,/^(/s/before after scalar same edit prev/before after scalar same stable prev/' ZfChanged
mutate typememos-flow '/^(thm ZfChanged$/,/^(/s/left (flow h) (keys h) prev/right (flow h) (keys h) prev/' ZfChanged
mutate typememos-induct '/^(thm ZfChanged$/,/^(/s/keep t v h b G c w/keep v t h b G c w/' ZfChanged
mutate typememos-premise '/^(thm ZfDomain$/,/^(/s/old P init memo incr ask/old P init incr memo ask/' ZfDomain
mutate typememos-prior '/^(thm ZfDomain$/,/^(/s/older heads bound op/older heads bound made/' ZfDomain
mutate typememos-new-key '/^(thm ZfDomain$/,/^(/s/syntax (right (flow h) (keys h) prev)/older (right (flow h) (keys h) prev)/' ZfDomain
mutate typememos-trace-node '/^(thm ZfSound$/,/^(/s/calls mux separate updates (observed F ready)/calls mux separate updates (observed h ready)/' ZfSound
mutate chainwalk-tag '/^(thm ZgTag$/,/^(/s/(slice i below)/(slice len below)/' ZgTag
mutate chainwalk-offset '/^(thm ZgOffset$/,/^(/s/off p j actual sum goal/off j p sum actual goal/' ZgOffset
mutate chainwalk-one '/^(thm ZgOne$/,/^(/s/Pk1 (BiS i)/Pk2 (BiS i)/' ZgOne
mutate chainwalk-two '/^(thm ZgTwo$/,/^(/s/Pk2 (BiS (BiS i))/Pk1 (BiS (BiS i))/' ZgTwo
mutate chainwalk-link '/^(thm ZgSeven$/,/^(/s/PdNext BiS i Pk6 (FsSix i)/PdNext BiS i Pk7 (FsSix i)/' ZgSeven
mutate chainwalk-end '/^(thm ZgStop$/,/^(/s/(stop p zero)/(stop McZero zero)/' ZgStop
mutate chainwalk-children '/^(thm ZgHit$/,/^(/s/yes p nz ok u v/yes p nz ok v u/' ZgHit
mutate chainwalk-next '/^(thm ZgSkip$/,/^(/s/noTag p z nz bad rest/noTag z p nz bad rest/' ZgSkip
mutate chainwalk-first '/^(thm ZgSkip$/,/^(/s/noLeft p z nz ok bad rest/noLeft p z nz bad ok rest/' ZgSkip
mutate chainwalk-second '/^(thm ZgSkip$/,/^(/s/noRight p z nz ok u bad rest/noRight p z nz ok bad u rest/' ZgSkip
mutate chainwalk-tail '/^(thm ZgSkip$/,/^(/s/next p nz reject/next (link p) nz reject/' ZgSkip
mutate chainwalk-equal '/^(thm ZgCode$/,/^(/s/McWordEq t k/McWordEq t x/' ZgCode
mutate chainwalk-right '/^(thm ZgCode$/,/^(/s/McWordEq r y/McWordEq r x/' ZgCode
mutate chainwalk-zero '/^(thm ZgStep$/,/^(/s/McWordEq p McZero) miss begin/McWordEq p k) miss begin/' ZgStep
mutate chainwalk-follow '/^(thm ZgStep$/,/^(/s/ZgSeven inj sep/ZgTwo inj sep/' ZgStep
mutate chainwalk-wrong-child '/^(thm ZgStep$/,/^(/s/ZgTwo inj sep/ZgOne inj sep/' ZgStep
mutate chainwalk-win '/^(thm ZgStep$/,/^(/s/win stop p nz kind l/win stop p nz l kind/' ZgStep
mutate chainwalk-mismatch '/^(thm ZgStep$/,/^(/s/(s kind l bad)/(s kind kind bad)/' ZgStep
mutate chainwalk-walk '/^(thm ZgWalk$/,/^(/s/buf v slice/buf p slice/' ZgWalk
mutate chainwalk-fixed '/^(def ZgLoop /,/^(/s/(P start)/(P McZero)/' ZgWalk
mutate chainwalk-case '/^(thm ZgScanCase$/,/^(/s/(eq (scan (link i)) trace)/(eq (scan i) trace)/' ZgScanCase
mutate chainwalk-reject '/^(thm ZgScanCase$/,/^(/s/(two ok u bad)/(two ok ok bad)/' ZgScanCase
mutate chainwalk-exclusive '/^(thm ZgExclusive$/,/^(/s/(live zero)/(live (RwId i))/' ZgExclusive
mutate chainwalk-rest '/^(thm ZgExclusive$/,/^(/s/(tail rest)/(tail run)/' ZgExclusive
mutate chainwalk-unique '/^(thm ZgUnique$/,/^(/s/(bad ok u v (McWordEq i z))/(bad ok v u (McWordEq i z))/' ZgUnique
mutate chainwalk-start '/^(thm ZgStart$/,/^(/s/(step McZero/(step k/' ZgStart
mutate chainwalk-empty '/^(thm ZgStart$/,/^(/s/McZero) miss (CxGet/McZero) CxNone (CxGet/' ZgStart
mutate chainwalk-room '/^(thm ZgMatch$/,/^(/s/HzAdd max len i Pk2 s/HzAdd max len i Pk1 s/' ZgMatch
mutate chainwalk-get '/^(thm ZgMatch$/,/^(/s/CxOkGet data len j left/CxOkGet data len s left/' ZgMatch
mutate chainwalk-return '/^(thm ZgMatch$/,/^(/s/(CxSome p) link h b ok d/(CxSome x) link h b ok d/' ZgMatch
mutate chainwalk-check '/^(thm ZgCheck$/,/^(/s/pass (change body)/pass body/' ZgCheck
mutate chainwalk-bind '/^(thm ZgBind$/,/^(/s/change z next/change y next/' ZgBind
mutate chainwalk-bound '/^(thm ZgBound$/,/^(/s/ZgBind h b ok op max y/ZgBind h b ok op max x/' ZgBound
mutate chainwalk-times '/^(thm ZgTimes$/,/^(/s/ZgBound h b ok ZcDiv max x y/ZgBound h b ok ZcDiv max y x/' ZgTimes
mutate chainwalk-rem '/^(thm ZgRem$/,/^(/s/ZgBind h b ok ZcMod x y/ZgBind h b ok ZcMod y x/' ZgRem
mutate chainwalk-add '/^(thm ZgAdd$/,/^(/s/ZgBound h b ok CxDiff max x y/ZgBound h b ok CxDiff max y x/' ZgAdd
mutate chainwalk-fold '/^(thm ZgFold$/,/^(/s/ZgAdd h b ok max m r/ZgAdd h b ok max r m/' ZgFold
mutate chainwalk-charge '/^(thm ZgCharge$/,/^(/s/(change c next)/(change b next)/' ZgCharge
mutate chainwalk-debit '/^(thm ZgCharge$/,/^(/s/CxOkSub max b Pk1 c/CxOkSub max b Pk1 b/' ZgCharge
mutate chainwalk-key '/^(thm ZgProgram$/,/^(/s/ZgFold h c ok max a L (idx k) (idx x)/ZgFold h c ok max a L (idx x) (idx k)/' ZgProgram
mutate chainwalk-multiplier '/^(thm ZgProgram$/,/^(/s/ZgFold h c ok max e L u/ZgFold h c ok max a L u/' ZgProgram
mutate chainwalk-fuel '/^(thm ZgProgram$/,/^(/s/(change q c)/(change q b)/' ZgProgram
mutate chainwalk-index '/^(thm ZgProgram$/,/^(/s/(change q c)/(change v c)/' ZgProgram
mutate chainwalk-unchanged '/^(thm ZgUnchanged$/,/^(/s/let q (ptr j)/let q j/' ZgUnchanged
mutate chainwalk-other '/^(thm ZgUnchanged$/,/^(/s/CxReadOther pick F u v q mux/CxReadOther pick F q v u mux/' ZgUnchanged
mutate chainwalk-outside '/^(thm ZgOutside$/,/^(/s/step F (data i) v/step F (data end) v/' ZgOutside
mutate chainwalk-apart '/^(thm ZgOutside$/,/^(/s/apart i low high/apart i high low/' ZgOutside
mutate chainwalk-insert '/^(thm ZgInsert$/,/^(/s/give F cap limit G size/give F cap limit F size/' ZgInsert
mutate chainwalk-layout '/^(thm ZgInsert$/,/^(/s/valid pre post reserve/valid post pre reserve/' ZgInsert
mutate chainwalk-pick '/^(thm ZgPicked$/,/^(/s/(give twice ready/(give end ready/' ZgPicked
mutate chainwalk-keep '/^(thm ZgReserved$/,/^(/s/(give F cap ready/(give F end ready/' ZgReserved
mutate chainwalk-move '/^(thm ZgReserved$/,/^(/s/(use H copy next)/(use F copy next)/' ZgReserved
mutate chainwalk-double '/^(thm ZgReserved$/,/^(/s/(use twice double/(use cap double/' ZgReserved
mutate chainwalk-publish '/^(thm ZgPushed$/,/^(/s/CxChecked (BiLt q L) write M/CxChecked (BiLt q L) write h/' ZgPushed
mutate chainwalk-push '/^(thm ZgPushed$/,/^(/s/stride count range valid pre post/stride count range valid post pre/' ZgPushed
mutate chainwalk-reread '/^(thm ZgPushed$/,/^(/s/CxRead ptr L q push/CxRead ptr L n push/' ZgPushed
mutate chainwalk-write '/^(thm ZgPushed$/,/^(/s/ZgOutside L ptr pick h M A/ZgOutside L ptr pick h M ptr/' ZgPushed
mutate chainwalk-cutoff '/^(thm ZgMissed$/,/^(/s/CxProceed (BiLt a cutoff)/CxProceed (BiLt a limit)/' ZgMissed
mutate chainwalk-reserve '/^(thm ZgMissed$/,/^(/s/ZgReserved F a end cap limit/ZgReserved F a end limit cap/' ZgMissed
mutate chainwalk-capacity '/^(thm ZgMissed$/,/^(/s/cap limit H actual h b ok mux/cap limit H cap h b ok mux/' ZgMissed
mutate chainwalk-bucket '/^(thm ZgDecision$/,/^(/s/CxRead ptr L q loop/CxRead ptr L n loop/' ZgDecision
mutate chainwalk-input '/^(thm ZgDecision$/,/^(/s/HxRaw raw key flag word at n F S/HxRaw raw key flag word at n h S/' ZgDecision
mutate chainwalk-decision '/^(thm ZgDecision$/,/^(/s/ZgUnique buf idx k x y p z t/ZgUnique buf idx k y x p z t/' ZgDecision
mutate chainwalk-no-hit '/^(thm ZgDecision$/,/^(/s/ZgExclusive buf idx k x y p t/ZgExclusive buf idx k x y t p/' ZgDecision
mutate chainwalk-skip-debit '/^(thm ZgLooked$/,/^(/s/cutoff max h b ok/cutoff max h L ok/' ZgLooked
mutate chainwalk-project '/^(thm ZgProject$/,/^(/s/loop prior h b ok/prior loop h b ok/' ZgProject
mutate chainwalk-recharge '/^(thm ZgProject$/,/^(/s/max h j ok mux/max h b ok mux/' ZgProject
mutate chainwalk-projection '/^(thm ZgProjection$/,/^(/s/(walk i x y F j G m v call)/(walk i y x F j G m v call)/' ZgProjection
mutate chainwalk-call '/^(thm ZgExec$/,/^(/s/i x y h b G c v mux nat/i x y h c G b v mux nat/' ZgExec
mutate rowpush-cell '/^(thm ZhCell$/,/^(/s/(BiNext BiZ a nat) base mux/nat base mux/' ZhCell
mutate rowpush-earlier '/^(thm ZhCell$/,/^(/s/(before j (BiNext (BiS j) a lt) other)/(before j inside other)/' ZhCell
mutate rowpush-store '/^(thm ZhCell$/,/^(/s/(McBack (G a) v hit)/hit/' ZhCell
mutate rowpush-capacity '/^(thm ZhCell$/,/^(/s/(BiRefl size)/(BiRefl a)/' ZhCell
mutate rowpush-end '/^(thm ZhEnd$/,/^(/s/NwNextCol at n Pk7 h/NwNextCol at n Pk6 h/' ZhEnd
mutate rowpush-stride '/^(thm ZhEnd$/,/^(/s/rows n (BiEq (BiS h))/rows n (BiEq h)/' ZhEnd
mutate rowpush-last '/^(thm ZhStep$/,/^(/s/step H i v nat/step F i v nat/' ZhStep
mutate rowpush-column-0 '/^(def ZhRow /,/^(/s/(r Rw0)/(r Rw1)/' ZhEight
mutate rowpush-column-1 '/^(def ZhRow /,/^(/s/(r Rw1)/(r Rw2)/' ZhEight
mutate rowpush-column-2 '/^(def ZhRow /,/^(/s/(r Rw2)/(r Rw3)/' ZhEight
mutate rowpush-column-3 '/^(def ZhRow /,/^(/s/(r Rw3)/(r Ic4)/' ZhEight
mutate rowpush-column-4 '/^(def ZhRow /,/^(/s/(r Ic4)/(r Rw5)/' ZhEight
mutate rowpush-column-5 '/^(def ZhRow /,/^(/s/(r Rw5)/(r Rw6)/' ZhEight
mutate rowpush-column-6 '/^(def ZhRow /,/^(/s/(r Rw6)/(r Rw7)/' ZhEight
mutate rowpush-column-7 '/^(def ZhRow /,/^(/s/(r Rw7)/(r Rw0)/' ZhEight
mutate rowpush-order '/^(thm ZhEight$/,/^(/s/fact d (r Rw3) U3/fact d (r Rw3) U2/' ZhEight
mutate rowpush-range '/^(thm ZhEight$/,/^(/s/w7 (ZhStep A pick end F U6/w7 (ZhStep A pick end F U5/' ZhEight
mutate rowpush-bounds '/^(thm ZhEight$/,/^(/s/BiTrans (BiS i) end size lt room/BiTrans (BiS i) end size room lt/' ZhEight
mutate rowpush-publish '/^(thm ZhPublish$/,/^(/s/CxSet pick ptr q z/CxSet pick ptr L z/' ZhPublish
mutate rowpush-return '/^(thm ZhPublish$/,/^(/s/P G b z/P M b z/' ZhPublish
mutate rowpush-other '/^(thm ZhKeep$/,/^(/s/CxReadOther pick M (ptr q) z slot/CxReadOther pick M slot z (ptr q)/' ZhKeep
mutate rowpush-slot '/^(thm ZhKeep$/,/^(/s/CxReadOther pick V (A i) v slot/CxReadOther pick V (A i) v i/' ZhKeep
mutate rowpush-separate '/^(thm ZhFrame$/,/^(/s/apart G i valid/apart G slot valid/' ZhFrame
mutate rowpush-length '/^(thm ZhFrame$/,/^(/s/BiTrans (BiS i) end (len G) hi length/BiTrans (BiS i) end (len G) length hi/' ZhFrame
mutate rowpush-link '/^(thm ZhPush$/,/^(/s/CxOkGet ptr L q push/CxOkGet ptr L n push/' ZhPush
mutate rowpush-block '/^(thm ZhPush$/,/^(/s/give A M l f stores/give A M f l stores/' ZhPush
mutate rowpush-hold '/^(thm ZhPush$/,/^(/s/ZhKeep A pick end ptr q slot F M/ZhKeep A pick end ptr q slot H M/' ZhPush
mutate rowpush-position '/^(thm ZhPush$/,/^(/s/ZhFrame safe addr len slot L ptr G A/ZhFrame safe addr len slot L ptr M A/' ZhPush
mutate rowpush-reuse '/^(thm ZhReuse$/,/^(/s/stay move (pair (BiLe end cap)/stay move (pair (BiLe a cap)/' ZhReuse
mutate rowpush-fit '/^(thm ZhReuse$/,/^(/s/BiTrans end cap limit room/BiTrans end cap cutoff room/' ZhReuse
mutate rowpush-initial '/^(thm ZhEmpty$/,/^(/s/A n size F F b l f/A n size F F b f l/' ZhEmpty
mutate rowpush-cutoff '/^(thm ZhEmpty$/,/^(/s/limit cutoff F b ok small/limit size F b ok small/' ZhEmpty
mutate rowpush-start '/^(thm ZhEmpty$/,/^(/s/ZgStart A a max idx k x y/ZgStart A a max idx k y x/' ZhEmpty
mutate rowpush-bound '/^(thm ZhBound$/,/^(/s/ZcIndexed max alpha beta L/ZcIndexed max beta alpha L/' ZhBound
mutate rowpush-remainder '/^(thm ZhBound$/,/^(/s/BiSym q i/BiSym i q/' ZhBound
mutate rowpush-budget '/^(thm ZhThen$/,/^(/s/next F start ok/next F b ok/' ZhThen
mutate rowpush-resume '/^(thm ZhThen$/,/^(/s/budget (fn u BiI (CxOk (next q) F u ok))/budget (fn u BiI (CxOk (next i) F u ok))/' ZhThen
mutate rowpush-prefix '/^(thm ZhNode$/,/^(/s/ZhBound inj sep max alpha beta/ZhBound inj sep max beta alpha/' ZhNode
mutate rowpush-selected '/^(thm ZhNode$/,/^(/s/ZcLooked inj sep raw key flag word idx at view L ptr pick i x y q/ZcLooked inj sep raw key flag word idx at view L ptr pick i y x q/' ZhNode
mutate rowpush-data '/^(thm ZhNode$/,/^(/s/use n A size count pre/use n ptr size count pre/' ZhNode
mutate rowpush-remaining '/^(thm ZhNode$/,/^(/s/next head run/next head head/' ZhNode
mutate vectorcopy-keep '/^(thm ZiPrefix$/,/^(/s/(keep j)/(keep i)/' ZiPrefix
mutate vectorcopy-extend '/^(thm ZiWiden$/,/^(/s/(BiTrans (BiS i) a end before le)/before/' ZiWiden
mutate vectorcopy-ordered '/^(thm ZiCopied$/,/^(/s/(apart j i lt bound)/(apart i j lt bound)/' ZiCopied
mutate vectorcopy-stage '/^(thm ZiCopied$/,/^(/s/ZhStep A pick (BiS i) F V i v nat/ZhStep A pick (BiS i) F F i v nat/' ZiCopied
mutate vectorcopy-read '/^(thm ZiCopied$/,/^(/s/mux base nat old read/mux base nat old (RwId v)/' ZiCopied
mutate vectorcopy-write '/^(thm ZiCopied$/,/^(/s/CxReadOther pick W (A j) x (D i)/CxReadOther pick W (A j) x (D j)/' ZiCopied
mutate vectorcopy-old '/^(thm ZiGrow$/,/^(/s/(copy i live)/(copy i fresh)/' ZiGrow
mutate vectorcopy-twice '/^(thm ZiGrow$/,/^(/s/use twice sum/use cap sum/' ZiGrow
mutate vectorcopy-destination '/^(thm ZiGrow$/,/^(/s/give B/give D/' ZiGrow
mutate vectorcopy-size '/^(thm ZiGrow$/,/^(/s/make size bound/make end bound/' ZiGrow
mutate vectorcopy-nochange '/^(thm ZiIdle$/,/^(/s/(RwId (F (D i)))/(RwId (F (A i)))/' ZiIdle
mutate vectorcopy-transfer '/^(thm ZiTransfer$/,/^(/s/ZiWiden A pick F H a end extend prior/ZiWiden A pick F H a a extend prior/' ZiTransfer
mutate vectorcopy-enough '/^(thm ZiSpace$/,/^(/s/use cap enough/use end enough/' ZiSpace
mutate vectorcopy-overflow '/^(thm ZiSpace$/,/^(/s/valid overflow room kept/valid overflow room (RwId McZero)/' ZiSpace
mutate vectorcopy-step '/^(thm ZiBuild$/,/^(/s/give (next i V)/give V/' ZiBuild
mutate vectorcopy-disjoint '/^(thm ZiMoved$/,/^(/s/disjoint i j/disjoint j i/' ZiMoved
mutate vectorcopy-move '/^(thm ZiMoved$/,/^(/s/move overflow/move nat/' ZiMoved
mutate vectorcopy-reuse '/^(thm ZiStayed$/,/^(/s/still small/still (BiSelf end)/' ZiStayed
mutate vectorcopy-after '/^(thm ZiHead$/,/^(/s/ZgUnchanged L ptr pick F H/ZgUnchanged L ptr pick H F/' ZiHead
mutate vectorcopy-link '/^(thm ZiReread$/,/^(/s/ErStore k x y l f (F (ptr q))/ErStore k x y l f (H (ptr q))/' ZiReread
mutate vectorcopy-heap '/^(thm ZiInsert$/,/^(/s/ZiSpace inj sep D A pick F H/ZiSpace inj sep D A pick F F/' ZiInsert
mutate vectorcopy-field '/^(thm ZiField$/,/^(/s/CxOkGet data len j use/CxOkGet data len i use/' ZiField
mutate vectorcopy-seventh '/^(thm ZiLink$/,/^(/s/ZiField data len max i Pk7 t/ZiField data len max i Pk2 t/' ZiLink
mutate vectorcopy-tag '/^(thm ZiLink$/,/^(/s/CxOkNo A one link/CxOkNo A two link/' ZiLink
mutate vectorcopy-left '/^(thm ZiLink$/,/^(/s/CxOkNo B two link/CxOkNo B one link/' ZiLink
mutate vectorcopy-right '/^(thm ZiLink$/,/^(/s/CxOkNo C (CxSome p)/CxOkNo C (CxSome y)/' ZiLink
mutate vectorcopy-second '/^(thm ZiLink$/,/^(/s/ZiField data len max i Pk2 s right/ZiField data len max i Pk1 s right/' ZiLink
mutate vectorcopy-empty '/^(thm ZiZero$/,/^(/s/stop p empty/stop McZero empty/' ZiZero
mutate vectorcopy-more '/^(thm ZiMore$/,/^(/s/hop p nz bound/hop k nz bound/' ZiMore
mutate vectorcopy-zero '/^(thm ZiScan$/,/^(/s/McBack z McZero empty/McBack McZero z empty/' ZiScan
mutate vectorcopy-key '/^(thm ZiScan$/,/^(/s/ZiLink data len max idx k x y F z/ZiLink data len max idx k y x F z/' ZiScan
mutate vectorcopy-hop '/^(thm ZiScan$/,/^(/s/step z (ZiLink/step p (ZiLink/' ZiScan
mutate vectorcopy-match '/^(thm ZiHere$/,/^(/s/found nz bound first second/found nz bound second first/' ZiHere
mutate vectorcopy-prior '/^(thm ZiPrior$/,/^(/s/hop p nz bound/hop v nz bound/' ZiPrior
mutate vectorcopy-found '/^(thm ZiFound$/,/^(/s/miss F b ok v nz/miss F b ok p nz/' ZiFound
mutate vectorcopy-keyparts '/^(thm ZiFound$/,/^(/s/second tag a d/second tag d a/' ZiFound
mutate vectorcopy-miss '/^(thm ZiMissed$/,/^(/s/ZiScan D a max idx k x y F/ZiScan D a max idx k y x F/' ZiMissed
mutate vectorcopy-hit '/^(thm ZiHit$/,/^(/s/ZiFound D a max idx k x y F/ZiFound D a max idx k y x F/' ZiHit
mutate vectorcopy-resolve '/^(thm ZiResolve$/,/^(/s/ZiMissed inj sep raw key flag word idx at view L ptr pick k x y q/ZiMissed inj sep raw key flag word idx at view L ptr pick k y x q/' ZiResolve
mutate vectorcopy-budget '/^(thm ZiProject$/,/^(/s/ZhThen max alpha beta L idx k x y q b F start/ZhThen max alpha beta L idx k x y q start F start/' ZiProject
mutate vectorcopy-priorheap '/^(thm ZiRange$/,/^(/s/EzPrior at n V W i/EzPrior at n W V i/' ZiRange
mutate vectorcopy-range '/^(thm ZiRange$/,/^(/s/old i lt/old n lt/' ZiRange
mutate vectorcopy-memo '/^(thm ZiRange$/,/^(/s/RwMemo Rw5 Rw6 flag/RwMemo Rw6 Rw5 flag/' ZiRange
mutate vectorcopy-prefix '/^(thm ZiLayout$/,/^(/s/place i lt/place n lt/' ZiLayout
mutate vectorcopy-counter '/^(thm ZiInspect$/,/^(/s/pick (BiS n) A M z/pick n A M z/' ZiInspect
mutate vectorcopy-columns '/^(thm ZiInspect$/,/^(/s/put A H l f base/put A H f l base/' ZiInspect
mutate vectorcopy-capacity '/^(thm ZiObserved$/,/^(/s/use (addr F) (rows F) (capacity F)/use (addr F) (rows F) (rows F)/' ZiObserved
mutate vectorcopy-index '/^(thm ZiObserved$/,/^(/s/ZhBound inj sep max alpha beta/ZhBound inj sep max beta alpha/' ZiObserved
mutate vectorcopy-initial '/^(thm ZiSafe$/,/^(/s/ret result initial/initial/' ZiSafe
mutate vectorcopy-final '/^(thm ZiSafe$/,/^(/s/ret result valid/ret result initial/' ZiSafe
mutate vectorcopy-binary '/^(thm ZiBinary$/,/^(/s/closure k x y h b H c t/closure k y x h b H c t/' ZiBinary
mutate vectorcopy-post '/^(thm ZiPost$/,/^(/s/closure (word Pk3)/closure (word Pk10)/' ZiPost
mutate vectorcopy-history '/^(thm ZiHistory$/,/^(/s/closure (word i) x y/closure (word i) y x/' ZiHistory
mutate vectorcopy-fuel '/^(thm ZiHistory$/,/^(/s/stable (word i) x y h b G c/stable (word i) x y h c G b/' ZiHistory
mutate vectorcopy-issue '/^(thm ZiHistory$/,/^(/s/issue h G i/issue G h i/' ZiHistory
mutate vectorcopy-contract '/^(thm ZiContracts$/,/^(/s/observe k x y F start G b v made/observe k y x F start G b v made/' ZiContracts
mutate vectorcopy-sound '/^(thm ZiSound$/,/^(/s/closure kept (observed H good)/closure kept (observed h good)/' ZiSound
mutate nodefields-room '/^(thm ZjFieldRead$/,/^(/s/use n fits diff room add/use n fits diff fits add/' ZjFieldRead
mutate nodefields-reload '/^(thm ZjMaxCase$/,/^(/s/again (cont r)/(cont v) (cont r)/' ZjMaxCase
mutate nodefields-comparison '/^(thm ZjMaxCase$/,/^(/s/CxIf (BiLt (idx r) (idx v))/CxIf (BiLt (idx v) (idx r))/' ZjMaxCase
mutate nodefields-offset '/^(thm ZjMaxCase$/,/^(/s/ZgOffset inj sep D len max i off j sum/ZgOffset inj sep D len max i off i sum/' ZjMaxCase
mutate nodefields-again '/^(thm ZjMaxRun$/,/^(/s/ZiField D len max i off j cont H b ok room next/ZiField D len max i off i cont H b ok room next/' ZjMaxRun
mutate nodefields-select '/^(thm ZjMaxRead$/,/^(/s/give j x room sum/give j r room sum/' ZjMaxRead
mutate nodefields-order '/^(thm ZjMaxRead$/,/^(/s/HaWithin (idx r) (idx x)/HaWithin (idx x) (idx r)/' ZjMaxRead
mutate nodefields-down '/^(thm ZjLowerRead$/,/^(/s/down n other positive bound sum/down n other bound positive sum/' ZjLowerRead
mutate nodefields-flat '/^(thm ZjLowerRead$/,/^(/s/flat other (BiSym BiZ i eq)/flat other eq/' ZjLowerRead
mutate nodefields-app '/^(thm ZjLowerRead$/,/^(/s/yes tag (RwId r)/yes tag (RwId k)/' ZjLowerRead
mutate nodefields-halt '/^(thm ZjLowerRun$/,/^(/s/zero (BiLe Pk1) gt/zero (BiLe BiZ) gt/' ZjLowerRun
mutate nodefields-decrement '/^(thm ZjLowerRun$/,/^(/s/resume (word n) eq/resume r eq/' ZjLowerRun
mutate nodefields-minus '/^(thm ZjLowerRun$/,/^(/s/CxOkSub max i Pk1 n/CxOkSub max n Pk1 i/' ZjLowerRun
mutate nodefields-choose '/^(thm ZjChoose$/,/^(/s/CxCase B binary app/CxCase C binary app/' ZjChoose
mutate nodefields-tag '/^(thm ZjChoose$/,/^(/s/inr A (Or B (Or C D))/inr A (Or B (Or D C))/' ZjChoose
mutate nodefields-local '/^(thm ZjPrefix$/,/^(/s/give l x loose/give l McZero loose/' ZjPrefix
mutate nodefields-bound '/^(thm ZjPrefix$/,/^(/s/finish (word n)/finish (word room)/' ZjPrefix
mutate nodefields-sum '/^(thm ZjPrefix$/,/^(/s/use room n yes fits/use n room yes fits/' ZjPrefix
mutate nodefields-leaf '/^(thm ZjRead$/,/^(/s/no l f leaf loose free/no f l leaf loose free/' ZjRead
mutate nodefields-key '/^(thm ZjRead$/,/^(/s/ZjPrefix word idx max k x/ZjPrefix word idx max x k/' ZjRead
mutate nodefields-add '/^(thm ZjResume$/,/^(/s/CxOkAdd max i Pk1 room n/CxOkAdd max i Pk1 n room/' ZjResume
mutate nodefields-zero '/^(thm ZjResume$/,/^(/s/CxOkNo B (body x) (body McZero)/CxOkNo B (body McZero) (body x)/' ZjResume
mutate nodefields-right '/^(thm ZjValues$/,/^(/s/ZjFieldRead D len max (idx y) Pk3/ZjFieldRead D len max (idx x) Pk3/' ZjValues
mutate nodefields-fourth '/^(thm ZjValues$/,/^(/s/ZjMaxRead inj sep D len max idx (idx x) Pk4/ZjMaxRead inj sep D len max idx (idx x) Pk3/' ZjValues
mutate nodefields-max '/^(thm ZjValues$/,/^(/s/take small large selected/take large small selected/' ZjValues
mutate nodefields-loose '/^(thm ZjValues$/,/^(/s/use u a v s t tag/use u a l s t tag/' ZjValues
mutate nodefields-free '/^(thm ZjValues$/,/^(/s/atom tag loose local/atom tag loose loose/' ZjValues
mutate nodefields-reread '/^(thm ZjPosted$/,/^(/s/CxRead ptr L q (store l f)/CxRead ptr L q (store f l)/' ZjPosted
mutate nodefields-post '/^(thm ZjPosted$/,/^(/s/ZjValues inj sep split A (at n BiZ)/ZjValues inj sep split A (at (BiS n) BiZ)/' ZjPosted
mutate nodefields-store '/^(thm ZjChecked$/,/^(/s/put A H l f base/put A H f l base/' ZjChecked
mutate nodefields-source '/^(thm ZjChecked$/,/^(/s/H b ok number bound back pushed/F b ok number bound back pushed/' ZjChecked
mutate nodefields-pre '/^(thm ZjOpens$/,/^(/s/give q head/give b head/' ZjOpens
mutate nodefields-guard '/^(thm ZjOpens$/,/^(/s/number bound back cases/number bound bound cases/' ZjOpens
mutate nodefields-closure '/^(thm ZjContracts$/,/^(/s/closed k x y F s G b/closed k x y F b G s/' ZjContracts
mutate nodefields-projection '/^(thm ZjContracts$/,/^(/s/project i x y F s G b/project i y x F s G b/' ZjContracts
mutate nodefields-sound '/^(thm ZjSound$/,/^(/s/number bound back mux stride/number bound bound mux stride/' ZjSound
mutate reachable-base '/^(thm ZkInitial$/,/^(/s/      init))))/      incr))))/' ZkInitial
mutate reachable-change '/^(thm ZkChange$/,/^(/s/change t v h b G c w/change v t h b G c w/' ZkChange
mutate reachable-advance '/^(thm ZkIncr$/,/^(/s/incr h b H c v/incr h c H b v/' ZkIncr
mutate reachable-input '/^(thm ZkIssue$/,/^(/s/issue h G i x y b c v/issue G h i x y b c v/' ZkIssue
mutate reachable-argument '/^(thm ZkIssue$/,/^(/s/any syntax old input call/any syntax old input syntax/' ZkIssue
mutate reachable-unpack '/^(thm ZkClosed$/,/^(/s/back k step/back x step/' ZkClosed
mutate reachable-application '/^(thm ZkClosed$/,/^(/s/h G i x y b c v (fn P/h G i y x b c v (fn P/' ZkClosed
mutate reachable-boot '/^(thm ZkHistory$/,/^(/s/boot (P origin) (init origin)/boot (P origin) (init H)/' ZkHistory
mutate reachable-induction '/^(thm ZkHistory$/,/^(/s/before (both G)/before (both h)/' ZkHistory
mutate reachable-prior '/^(thm ZkHistory$/,/^(/s/change t v h b G c w ready/change t v h b G c w any/' ZkHistory
mutate reachable-trace '/^(thm ZkHistory$/,/^(/s/use ready syntax old input call/use ready syntax old input ready/' ZkHistory
mutate reachable-issue '/^(thm ZkHistory$/,/^(/s/issue h G i x y b c v ready/issue h G i x y c b v ready/' ZkHistory
mutate reachable-transfer '/^(thm ZkUpgrade$/,/^(/s/ret transfer (fn good (safe U) good) after/ret transfer (fn good (safe U) good) before/' ZkUpgrade
mutate reachable-reverse '/^(thm ZkUpgrade$/,/^(/s/(-> (safe W) (safe U))/(-> (safe U) (safe W))/' ZkUpgrade
mutate reachable-publish '/^(thm ZkUpgrade$/,/^(/s/insert A H l f base/insert A H f l base/' ZkUpgrade
mutate reachable-result '/^(thm ZkLift$/,/^(/s/addr rows capacity k x y F start G b v number bound back run/addr rows capacity k x y F start G b x number bound back run/' ZkLift
mutate reachable-exit '/^(thm ZkLift$/,/^(/s/before after)))/after before)))/' ZkLift
mutate reachable-preserve '/^(thm ZkContracts$/,/^(/s/closure k x y F s G b v ready run/closure k x y F s G b v ready ready/' ZkContracts
mutate reachable-project '/^(thm ZkContracts$/,/^(/s/project i x y F s G b/project i y x F s G b/' ZkContracts
mutate reachable-plus '/^(thm ZkCounter$/,/^(/s/CxOkAdd max i Pk1 room (BiS i)/CxOkAdd max i Pk1 room i/' ZkCounter
mutate reachable-subtract '/^(thm ZkCounter$/,/^(/s/CxSubtractBack (BiS room) Pk1 room/CxSubtractBack (BiS room) Pk1 i/' ZkCounter
mutate reachable-read '/^(thm ZkCounter$/,/^(/s/(CxSome (H slot) H)/(CxSome (h slot) H)/' ZkCounter
mutate reachable-value '/^(thm ZkCounter$/,/^(/s/(P A b (A slot))/(P h b (A slot))/' ZkCounter
mutate reachable-slot '/^(thm ZkSlot$/,/^(/s/origin h BiZ A BiZ (A slot)/origin h BiZ h BiZ (A slot)/' ZkSlot
mutate reachable-reload '/^(thm ZkSlot$/,/^(/s/origin h BiZ A BiZ (A slot)/origin h BiZ A BiZ (h slot)/' ZkSlot
mutate reachable-bounds '/^(thm ZkSlot$/,/^(/s/slot h BiZ nat fits/slot A BiZ nat fits/' ZkSlot
mutate reachable-stable '/^(thm ZkSlot$/,/^(/s/stable h ready fits/stable A ready fits/' ZkSlot
mutate reachable-five '/^(thm ZkFive$/,/^(/s/eq (PdPlus r Pk5) (add r)/eq (PdPlus r Pk5) (add a)/' ZkFive
mutate reachable-type '/^(thm ZkType$/,/^(/s/exit G BiZ v) bound done/exit G BiZ v) bound ready/' ZkType
mutate reachable-head '/^(thm ZkHead$/,/^(/s/ZkFive max size a nat bound fits/ZkFive max size a nat fits bound/' ZkHead
mutate reachable-roundtrip '/^(thm ZkRooms$/,/^(/s/bounded (word i)/bounded t/' ZkRooms
mutate reachable-align '/^(thm ZkRooms$/,/^(/s/proof (BiRefl i)/proof (BiRefl max)/' ZkRooms
mutate reachable-exact '/^(thm ZkReserve$/,/^(/s/BiTrans BiZ n limit nat fits/BiTrans BiZ n limit nat nat/' ZkReserve
mutate reachable-capacity '/^(thm ZkReserve$/,/^(/s/sep n (BiZeroOnly sep (BiS n) lt)/sep limit (BiZeroOnly sep (BiS n) lt)/' ZkReserve
mutate reachable-first '/^(thm ZkLoop$/,/^(/s/step i i A B initial lt room/step i i B B initial lt room/' ZkLoop
mutate reachable-room '/^(thm ZkLoop$/,/^(/s/BiTrans (BiS i) n cap lt fits/BiTrans i n cap lt fits/' ZkLoop
mutate reachable-unchanged '/^(thm ZkLoop$/,/^(/s/BiRefl (B j)/BiRefl (B i)/' ZkLoop
mutate reachable-clear '/^(thm ZkLoop$/,/^(/s/same B) (clear i lt)/same B) (clear n lt)/' ZkLoop
mutate reachable-strict '/^(thm ZkFill$/,/^(/s/BiStrict inj sep n nat/BiStrict inj sep BiZ (BiSelf BiZ)/' ZkFill
mutate reachable-end '/^(thm ZkFill$/,/^(/s/exit n/exit BiZ/' ZkFill
mutate reachable-data '/^(thm ZkVectors$/,/^(/s/ZkReserve sep IaEight limit IaNatural data/ZkReserve sep L limit count buckets/' ZkVectors
mutate reachable-buckets '/^(thm ZkVectors$/,/^(/s/ZkFill inj sep L ZkZero/ZkFill inj sep IaEight ZkZero/' ZkVectors
mutate reachable-stride '/^(thm ZkOrigin$/,/^(/s/ZhEnd at BiZ stride/ZhEnd at Pk1 stride/' ZkOrigin
mutate reachable-key '/^(thm ZkOrigin$/,/^(/s/(end prefix agree)/agree/' ZkOrigin
mutate reachable-initial '/^(thm ZkSeed$/,/^(/s/ZkVectors inj sep L m count room enough/ZkVectors inj sep L m count enough room/' ZkSeed
mutate reachable-words '/^(thm ZkSeed$/,/^(/s/make ceiling limit size/make ceiling size limit/' ZkSeed
mutate reachable-seed '/^(thm ZkSeed$/,/^(/s/buckets j lt/cells j lt/' ZkSeed
mutate reachable-sound '/^(thm ZkSound$/,/^(/s/limit ceiling ptr count empty stride frame initialized/ceiling limit ptr count empty stride frame initialized/' ZkSound
mutate descriptor-order '/^(thm ZlInject$/,/^(/s/JfEarlier at IaEight n BiZ m BiZ/JfEarlier at IaEight n Pk1 m BiZ/' ZlInject
mutate descriptor-reverse '/^(thm ZlInject$/,/^(/s/JfEarlier at IaEight m BiZ n BiZ/JfEarlier at IaEight n BiZ m BiZ/' ZlInject
mutate descriptor-count '/^(thm ZlLength$/,/^(/s/ZlInject inj sep at m (BiS n)/ZlInject inj sep at m n/' ZlLength
mutate descriptor-stride '/^(thm ZlLength$/,/^(/s/ZhEnd at n stride/ZhEnd at m stride/' ZlLength
mutate descriptor-successor '/^(thm ZlNatural$/,/^(/s/(nextA j)/(nextB j)/' ZlNatural
mutate descriptor-prefix '/^(thm ZlAddress$/,/^(/s/(BlBefore i end live)/(BlBefore end i live)/' ZlAddress
mutate descriptor-rows '/^(thm ZlLayout$/,/^(/s/ZlLength inj sep at n m stride nn nm length/ZlLength inj sep at m n stride nm nn length/' ZlLayout
mutate descriptor-end '/^(thm ZlLayout$/,/^(/s/ZlAddress inj sep (addr U) A end/ZlAddress inj sep (addr U) A (at n BiZ)/' ZlLayout
mutate descriptor-base '/^(thm ZlLayout$/,/^(/s/baseU base start/baseF base start/' ZlLayout
mutate descriptor-origin '/^(thm ZlFirst$/,/^(/s/ZlInject inj sep at n Pk1/ZlInject inj sep at n BiZ/' ZlFirst
mutate descriptor-sentinel '/^(thm ZlFirst$/,/^(/s/ZhEnd at BiZ stride/ZhEnd at Pk1 stride/' ZlFirst
mutate descriptor-reuse '/^(thm ZlReserved$/,/^(/s/(finish cap same/(finish need same/' ZlReserved
mutate descriptor-double '/^(thm ZlReserved$/,/^(/s/(HvChoice need twice limit (BiEq size)/(HvChoice need cap limit (BiEq size)/' ZlReserved
mutate descriptor-index '/^(def ZlStep /,/^(/s/(A a) v/(A (BiS a)) v/' ZlBounds
mutate descriptor-increment '/^(def ZlStep /,/^(/s/K A (BiS a) size/K A a size/' ZlBounds
mutate descriptor-fixed '/^(def ZlStep /,/^(/s/K A (BiS a) size/K A (BiS a) (BiS size)/' ZlBounds
mutate descriptor-free '/^(def ZlSequence /,/^(/s/ZlStep pick (r Ic4)/ZlStep pick (r Rw3)/' ZlBounds
mutate descriptor-link '/^(def ZlSequence /,/^(/s/ZlStep pick (r Rw7)/ZlStep pick (r Rw6)/' ZlBounds
mutate descriptor-size '/^(thm ZlEight$/,/^(/s/ZlBounds pick r K A a size H run/ZlBounds pick r K A size a H run/' ZlEight
mutate descriptor-last '/^(thm ZlRun$/,/^(/s/BlBefore h size fits/BlBefore g size fits/' ZlRun
mutate descriptor-guard '/^(thm ZlRun$/,/^(/s/push h q8 fits post/push h q8 b6 post/' ZlRun
mutate descriptor-fields '/^(def ZlPush /,/^(/s/ErStore k x y l f link/ErStore k x y f l link/' ZlPosted
mutate descriptor-publish '/^(def ZlPublish /,/^(/s/CxPut pick M (ptr q) z/CxPut pick M (ptr b) z/' ZlPosted
mutate descriptor-tag '/^(def ZlPush /,/^(/s/ZlPublish ptr q pick (word a)/ZlPublish ptr q pick k/' ZlPosted
mutate descriptor-after '/^(def ZlPublish /,/^(/s/(ZlSeen addr len capacity U A a size)/(ZlSeen addr len capacity M A a size)/' ZlPosted
mutate descriptor-limit '/^(thm ZlPosted$/,/^(/s/A a size H pushes/A a a H pushes/' ZlPosted
mutate descriptor-values '/^(thm ZlPosted$/,/^(/s/give l f values lt/give f l values lt/' ZlPosted
mutate descriptor-hit '/^(thm ZlCapacity$/,/^(/s/(ret keeps valid)/(ret (fn I RwAddr c BiI w MsWord (HvValid (len F) (capacity F) limit)) valid)/' ZlCapacity
mutate descriptor-reserve '/^(thm ZlCapacity$/,/^(/s/ZlReserved D A pick F H a need/ZlReserved D A pick H F a need/' ZlCapacity
mutate descriptor-seen '/^(thm ZlCapacity$/,/^(/s/BiSym (capacity U) size actual/BiSym (capacity F) size actual/' ZlCapacity
mutate descriptor-length '/^(thm ZlCapacity$/,/^(/s/BiSym (len U) need length/BiSym (len U) a length/' ZlCapacity
mutate descriptor-spare '/^(def ZlCases /,/^(/s/a (BlP8 a) (capacity F)/a a (capacity F)/' ZlCapacity
mutate descriptor-head '/^(thm ZlQuietSteps$/,/^(/s/(valid G) (store (FxFive (idx t)))/(valid G) (store q)/' ZlQuietSteps
mutate descriptor-fresh '/^(thm ZlQuietSteps$/,/^(/s/(ZbTick inj sep safe word idx max pick slot/(ZbTick inj sep safe word idx max pick limit/' ZlQuietSteps
mutate descriptor-data '/^(thm ZlQuietSteps$/,/^(/s/keep h v (data j) ready/keep h v slot ready/' ZlQuietSteps
mutate descriptor-type '/^(thm ZlQuietSteps$/,/^(/s/SzTail inj sep idx addr len max pick t v/SzTail inj sep idx addr len max pick v t/' ZlQuietSteps
mutate descriptor-seed '/^(thm ZlInduct$/,/^(/s/bare origin) seed/bare H) seed/' ZlInduct
mutate descriptor-node '/^(thm ZlInduct$/,/^(/s/issued (word i) x y F j G/issued (word i) x y G j F/' ZlInduct
mutate descriptor-memo '/^(thm ZlInduct$/,/^(/s/change t v F j G b w/change v t F j G b w/' ZlInduct
mutate descriptor-incr '/^(thm ZlInduct$/,/^(/s/incr F j G b v/incr F b G j v/' ZlInduct
mutate descriptor-first '/^(thm ZlBoot$/,/^(/s/stride frame initial length/stride frame initial size/' ZlBoot
mutate descriptor-arrays '/^(thm ZlBoot$/,/^(/s/give limit room fits one buckets cells fresh/give limit room fits one cells buckets fresh/' ZlBoot
mutate descriptor-ceiling '/^(thm ZlBoot$/,/^(/s/BiSym cap IaEight size (fn i BiI (BiLe i ceiling)) room/BiSym cap IaEight size (fn i BiI (BiLe i max)) room/' ZlBoot
mutate descriptor-exit '/^(thm ZlLift$/,/^(/s/ret transfer (fn ready (safe U) ready) after/ret transfer (fn ready (safe U) ready) before/' ZlLift
mutate descriptor-buffer '/^(thm ZlLift$/,/^(/s/ends buffer moved/moved/' ZlLift
mutate descriptor-placement '/^(thm ZlLift$/,/^(/s/good base length start Q/good base length actual Q/' ZlLift
mutate descriptor-push '/^(thm ZlLift$/,/^(/s/put A H l f base good/put A H f l base good/' ZlLift
mutate descriptor-updates '/^(thm ZlValid$/,/^(/s/view safe max pick slot limit quiet/view safe max pick limit slot quiet/' ZlValid
mutate descriptor-cutoff '/^(thm ZlValid$/,/^(/s/alpha beta L ptr pick limit cutoff addr len capacity$/alpha beta L ptr pick cutoff limit addr len capacity/' ZlValid
mutate descriptor-capacity '/^(thm ZlContracts$/,/^(/s/valid F ready/valid G ready/' ZlContracts
mutate descriptor-closure '/^(thm ZlContracts$/,/^(/s/closure k x y F s G b v ready run/closure k x y F s G b v ready call/' ZlContracts
mutate descriptor-start '/^(thm ZlSound$/,/^(/s/right cells valid start/left cells valid start/' ZlSound
mutate initial-vector-reuse '/^(thm ZmExact$/,/^(/s/(BiZeroOnly sep n low)/(BiZeroOnly sep cap low)/' ZmExact
mutate initial-vector-double '/^(thm ZmExact$/,/^(/s/(BiZeroOnly sep (BiS n) lower)/(BiZeroOnly sep n lower)/' ZmExact
mutate initial-vector-pick '/^(thm ZmExact$/,/^(/s/(chosen n) requested/(chosen BiZ) requested/' ZmExact
mutate initial-vector-bound '/^(thm ZmRoom$/,/^(/s/ZmExact sep n limit cap run/ZmExact sep cap limit n run/' ZmRoom
mutate initial-vector-index '/^(thm ZmSlice$/,/^(/s/(read i (BiSym/(read n (BiSym/' ZmSlice
mutate initial-vector-end '/^(thm ZmSlice$/,/^(/s/BiSym n count length/BiSym count n length/' ZmSlice
mutate initial-vector-zero '/^(thm ZmSlice$/,/^(/s/word done zero i lt/word done zero count lt/' ZmSlice
mutate initial-vector-address '/^(thm ZmReady$/,/^(/s/IaNatural base array start/IaNatural array base start/' ZmReady
mutate initial-vector-size '/^(thm ZmReady$/,/^(/s/exact (BiEq (capacity origin)) cap/count (BiEq (capacity origin)) cap/' ZmReady
mutate initial-vector-slice '/^(thm ZmReady$/,/^(/s/origin ptr buckets zero heads/origin A buckets zero heads/' ZmReady
mutate initial-vector-swap '/^(thm ZmReady$/,/^(/s/IaBoth inj sep L ceiling bc bn B dc dn D/IaBoth inj sep L ceiling dc dn D bc bn B/' ZmReady
mutate initial-vector-store '/^(thm ZmReady$/,/^(/s/(cleared i lt)/(cleared dn lt)/' ZmReady
mutate initial-vector-counter '/^(thm ZmReady$/,/^(/s/RwTrans (origin slot)/RwTrans (origin L)/' ZmReady
mutate initial-vector-frame '/^(thm ZmOrigin$/,/^(/s/slot bare origin) (FbBase/slot bare word) (FbBase/' ZmOrigin
mutate physical-init-stream-start '/^(thm ZnStream$/,/^(/s/(init B)/(init (fn j BiI start))/' ZnStream
mutate physical-init-stream-counter '/^(thm ZnStream$/,/^(/s/(step i k B B before/(step k i B B before/' ZnStream
mutate physical-init-stream-value '/^(thm ZnStream$/,/^(/s/(BiRefl value) (fn j/(BiRefl start) (fn j/' ZnStream
mutate physical-init-cells-next '/^(thm ZnCells$/,/^(/s/A h (BiS k) k v/A h (BiS k) (BiS k) v/' ZnCells
mutate physical-init-cells-previous '/^(thm ZnCells$/,/^(/s/(prior j old)/(prior k old)/' ZnCells
mutate physical-init-cells-prefix '/^(thm ZnCells$/,/^(/s/(push k h nat prior)/(push i h nat prior)/' ZnCells
mutate physical-init-copy-before '/^(thm ZnZeroCopy$/,/^(/s/(RwId (F j))/(RwId (G j))/' ZnZeroCopy
mutate physical-init-copy-after '/^(thm ZnZeroCopy$/,/^(/s/(A i) (H (D i))/(D i) (H (A i))/' ZnZeroCopy
mutate physical-init-copy-empty '/^(thm ZnZeroCopy$/,/^(/s/(sep i bad/(sep (BiS i) bad/' ZnZeroCopy
mutate physical-init-reserve-heap '/^(thm ZnReserve$/,/^(/s/ZnZeroCopy sep D A pick F G/ZnZeroCopy sep D A pick G F/' ZnReserve
mutate physical-init-reserve-reuse '/^(thm ZnReserve$/,/^(/s/(BiSym size BiZ eq)/eq/' ZnReserve
mutate physical-init-reserve-grow '/^(thm ZnReserve$/,/^(/s/(FxPick n BiZ limit/(FxPick n n limit/' ZnReserve
mutate physical-init-pair-buckets '/^(thm ZnPair$/,/^(/s/pick F H L limit bc br/pick F H L limit dc br/' ZnPair
mutate physical-init-pair-data '/^(thm ZnPair$/,/^(/s/pick H J IaStride limit dc dr/pick F J IaStride limit dc dr/' ZnPair
mutate physical-init-pair-slot '/^(thm ZnPair$/,/^(/s/CxReadNow pick pre slot zero/CxReadNow pick pre L zero/' ZnPair
mutate physical-init-writes-index '/^(thm ZnWrites$/,/^(/s/(store h (IaAt k)/(store h (IaAt i)/' ZnWrites
mutate physical-init-writes-value '/^(thm ZnWrites$/,/^(/s/(store h (IaAt k) (word value)/(store h (IaAt k) (word start)/' ZnWrites
mutate physical-init-writes-bound '/^(thm ZnWrites$/,/^(/s/(IaSafe k cap room)/(IaSafe k limit room)/' ZnWrites
mutate physical-init-other-first '/^(thm ZnOther$/,/^(/s/(RwId (F u))/(RwId (G u))/' ZnOther
mutate physical-init-other-address '/^(thm ZnOther$/,/^(/s/(CxReadOther pick h (A i) v u/(CxReadOther pick h (A u) v u/' ZnOther
mutate physical-init-other-separate '/^(thm ZnOther$/,/^(/s/(apart i live)/(apart u live)/' ZnOther
mutate physical-init-keep-capacity '/^(thm ZnKeep$/,/^(/s/(count (BiLt j) live)/(fit (BiLt j) live)/' ZnKeep
mutate physical-init-keep-length '/^(thm ZnKeep$/,/^(/s/(fit (BiLt j) live)/(count (BiLt j) live)/' ZnKeep
mutate physical-init-keep-bucket '/^(thm ZnKeep$/,/^(/s/(last (ptr j) mux/(last slot mux/' ZnKeep
mutate physical-init-separated-full '/^(thm ZnSeparated$/,/^(/s/(full (BiEq (len origin)) length)/(full (BiEq (capacity origin)) length)/' ZnSeparated
mutate physical-init-separated-base '/^(thm ZnSeparated$/,/^(/s/A cap nat base array start/A cap nat array base start/' ZnSeparated
mutate physical-init-separated-address '/^(thm ZnSeparated$/,/^(/s/(apart origin i good live)/(apart origin cap good live)/' ZnSeparated
mutate initial-vector-call '/^(thm ZmSound$/,/^(/s/origin count empty base initialized/h count empty base initialized/' ZmSound
mutate physical-init-code '/^(thm ZnCode$/,/^(/s/(CxPut pick pre slot/(CxPut pick H slot/' ZnCode
mutate physical-init-bounds-buckets '/^(thm ZnBounds$/,/^(/s/J bn K buckets/K bn K buckets/' ZnBounds
mutate physical-init-bounds-data '/^(thm ZnBounds$/,/^(/s/dc K dn G data/dc J dn G data/' ZnBounds
mutate physical-init-bounds-size '/^(thm ZnBounds$/,/^(/s/(size (BiEq dn) end)/(size (BiEq bn) end)/' ZnBounds
mutate physical-init-ready-first '/^(thm ZnReady$/,/^(/s/pre H J K origin prog/pre J H K origin prog/' ZnReady
mutate physical-init-ready-apart '/^(thm ZnReady$/,/^(/s/origin A dn dc$/origin A dn bc/' ZnReady
mutate physical-init-ready-keep '/^(thm ZnReady$/,/^(/s/dn J K origin mux/dn J H origin mux/' ZnReady
mutate physical-init-ready-read '/^(thm ZnReady$/,/^(/s/(kept i lt) (heads i lt)/(heads i lt) (kept i lt)/' ZnReady
mutate physical-init-ready-fresh '/^(thm ZnReady$/,/^(/s/(J slot) (word BiZ) counter/(K slot) (word BiZ) counter/' ZnReady
mutate bucket-peak-inspect-witness '/^(thm ZoInspect$/,/^(/s/(each j live)/(each L live)/' ZoInspect
mutate bucket-peak-inspect-empty '/^(thm ZoInspect$/,/^(/s/BiSym n BiZ eq P zero/eq P zero/' ZoInspect
mutate bucket-peak-exists-empty '/^(thm ZoExists$/,/^(/s/(zero BiZ)/(zero L)/' ZoExists
mutate bucket-peak-exists-bound '/^(thm ZoExists$/,/^(/s/(old j lt)/(old i lt)/' ZoExists
mutate bucket-peak-exists-cell '/^(thm ZoExists$/,/^(/s/(hit (BiS i) i (BiSelf (BiS i)))/(hit (BiS i) BiZ (BiSelf (BiS i)))/' ZoExists
mutate bucket-peak-unique-right '/^(thm ZoUnique$/,/^(/s/(lower m n b a)/(lower n m a b)/' ZoUnique
mutate bucket-peak-unique-natural '/^(thm ZoUnique$/,/^(/s/(normal y q)/(normal x p)/' ZoUnique
mutate bucket-peak-scanpeak-step '/^(thm ZoScanPeak$/,/^(/s/(step i ni/(step L ni/' ZoScanPeak
mutate bucket-peak-scanpeak-keep '/^(thm ZoScanPeak$/,/^(/s/ZoInspect idx ptr i h n prior/ZoInspect idx ptr i h m prior/' ZoScanPeak
mutate bucket-peak-scanpeak-take '/^(thm ZoScanPeak$/,/^(/s/(hit (BiS i) i (BiSelf (BiS i)))/(hit (BiS i) BiZ (BiSelf (BiS i)))/' ZoScanPeak
mutate bucket-peak-stable-bound '/^(thm ZoStable$/,/^(/s/(bounded j lt)/(bounded L lt)/' ZoStable
mutate bucket-peak-stable-witness '/^(thm ZoStable$/,/^(/s/(give j lt/(give L lt/' ZoStable
mutate bucket-peak-quiet-counter '/^(thm ZoQuiet$/,/^(/s/BiSym i slot counter/BiSym slot i counter/' ZoQuiet
mutate bucket-peak-quiet-data '/^(thm ZoQuiet$/,/^(/s/(apart h k ready bound)/(apart h i ready bound)/' ZoQuiet
mutate bucket-peak-zero-value '/^(thm ZoZero$/,/^(/s/(BiSelf (idx McZero))/(BiSelf BiZ)/' ZoZero
mutate bucket-peak-zero-heads '/^(thm ZoZero$/,/^(/s/(heads j live)/(heads L live)/' ZoZero
mutate bucket-peak-publish-offset '/^(thm ZoPublish$/,/^(/s/HxPut inj sep pick ptr h L q z/HxPut inj sep pick ptr h L L z/' ZoPublish
mutate bucket-peak-publish-bound '/^(thm ZoPublish$/,/^(/s/(older j live)/(older q bound)/' ZoPublish
mutate bucket-peak-publish-witness '/^(thm ZoPublish$/,/^(/s/(use q bound exact)/(use L bound exact)/' ZoPublish
mutate bucket-peak-index-stored '/^(thm ZoIndex$/,/^(/s/(read G law nat)/(read h law nat)/' ZoIndex
mutate bucket-peak-index-original '/^(thm ZoIndex$/,/^(/s/ZoStable idx ptr L h G/ZoStable idx ptr L G h/' ZoIndex
mutate bucket-peak-length-length '/^(thm ZoLength$/,/^(/s/(at (counts n) BiZ)/(at (sizes n) BiZ)/' ZoLength
mutate bucket-peak-length-capacity '/^(thm ZoLength$/,/^(/s/(BiEq (cap G) (sizes n))/(BiEq (cap G) (counts n))/' ZoLength
mutate bucket-peak-empty-credit '/^(def ZoFlag /s/McEmpty/McYes/' ZoEmpty
mutate bucket-peak-empty-status '/^(thm ZoEmpty$/,/^(/s/(P McEmpty)/(P McNo)/' ZoEmpty
mutate bucket-peak-memo-rows '/^(thm ZoMemo$/,/^(/s/(BiRefl (rows G))/(BiRefl (rows h))/' ZoMemo
mutate bucket-peak-memo-address '/^(thm ZoMemo$/,/^(/s/(places n j)/(places n i)/' ZoMemo
mutate bucket-peak-memo-status '/^(thm ZoMemo$/,/^(/s/(P McPending) empty/(P McPending) wait/' ZoMemo
mutate physical-init-call '/^(thm ZnSound$/,/^(/s/ptr origin safe$/ptr h safe/' ZnSound
mutate bucket-peak-observe-index '/^(thm ZoObserve$/,/^(/s/h n (scan h L) normal/h n (scan h n) normal/' ZoObserve
mutate bucket-peak-observe-size '/^(thm ZoObserve$/,/^(/s/(give length start cap)/(give length start length)/' ZoObserve
mutate bucket-peak-post-address '/^(thm ZoPosted$/,/^(/s/sizes (CxPut pick h (ptr q) z)/sizes (CxPut pick h q z)/' ZoPosted
mutate bucket-peak-post-index '/^(thm ZoPosted$/,/^(/s/q z a count mux/q z size count mux/' ZoPosted
mutate bucket-peak-heads-pair '/^(thm ZoHeads$/,/^(/s/ZnPair sep word pick slot L limit B D/ZnPair sep word pick slot L limit D B/' ZoHeads
mutate bucket-peak-heads-size '/^(thm ZoHeads$/,/^(/s/ZmExact sep IaStride limit dc/ZmExact sep L limit dc/' ZoHeads
mutate bucket-peak-heads-end '/^(thm ZoHeads$/,/^(/s/BiSym bn L end/BiSym L bn end/' ZoHeads
mutate bucket-peak-entry-heads '/^(thm ZoEntry$/,/^(/s/ptr L origin zero heads/ptr L J zero heads/' ZoEntry
mutate bucket-peak-entry-size '/^(thm ZoEntry$/,/^(/s/BiSym dc IaEight size/BiSym dc IaEight end/' ZoEntry
mutate bucket-peak-entry-zero '/^(thm ZoEntry$/,/^(/s/sizes origin BiZ A dn dc/sizes origin L A dn dc/' ZoEntry
mutate published-row-next-schedule '/^(thm ZpNext$/,/^(/s/(schedule n nat)/(schedule a nat)/' ZpNext
mutate published-row-next-stride '/^(thm ZpNext$/,/^(/s/(ZhEnd at n stride)/(ZhEnd at a stride)/' ZpNext
mutate published-row-base-zero '/^(thm ZpBase$/,/^(/s/BiSym BiZ (at BiZ BiZ) zero/BiSym (at BiZ BiZ) BiZ zero/' ZpBase
mutate published-row-base-sentinel '/^(thm ZpBase$/,/^(/s/ZpNext at counts BiZ/ZpNext at counts IaEight/' ZpBase
mutate published-row-below-scan '/^(thm ZpBelow$/,/^(/s/ZoScanPeak inj sep idx ptr scan L/ZoScanPeak inj sep idx ptr scan a/' ZpBelow
mutate published-row-below-upper '/^(thm ZpBelow$/,/^(/s/(upper j live)/(upper L live)/' ZpBelow
mutate published-row-buffer-retain '/^(thm ZpBuffer$/,/^(/s/ZiIdle D A pick F H/ZiIdle A D pick F H/' ZpBuffer
mutate published-row-buffer-copy '/^(thm ZpBuffer$/,/^(/s/ZiTransfer inj sep D A pick F H/ZiTransfer inj sep D A pick H F/' ZpBuffer
mutate published-row-buffer-range '/^(thm ZpBuffer$/,/^(/s/(PdLeEight a)/(PdLeEight cap)/' ZpBuffer
mutate published-row-same-prefix '/^(thm ZpSame$/,/^(/s/(step (writes H) prefix)/(step (writes F) prefix)/' ZpSame
mutate published-row-same-separate '/^(thm ZpSame$/,/^(/s/(apart i high)/(apart L high)/' ZpSame
mutate published-row-same-read '/^(thm ZpSame$/,/^(/s/ZgUnchanged L ptr pick F M/ZgUnchanged L ptr pick H M/' ZpSame
mutate published-row-resume-fields '/^(thm ZpResume$/,/^(/s/CxOkGet ptr L q (store l f)/CxOkGet ptr L q (store f l)/' ZpResume
mutate published-row-resume-link '/^(thm ZpResume$/,/^(/s/(CxGet ptr L q (store loose free))/(CxGet ptr L a (store loose free))/' ZpResume
mutate published-row-resume-publish '/^(thm ZpResume$/,/^(/s/(let send (ZlPublish ptr q pick (word a)/(let send (ZlPublish ptr q pick (word size)/' ZpResume
mutate published-row-fit-range '/^(thm ZpFit$/,/^(/s/(range a (BiUp a max/(range size (BiUp a max/' ZpFit
mutate published-row-fit-limit '/^(thm ZpFit$/,/^(/s/BiTrans size limit max small room/BiTrans size max limit small room/' ZpFit
mutate published-row-advance-row '/^(thm ZpAdvance$/,/^(/s/ZpNext at counts i stride/ZpNext at counts n stride/' ZpAdvance
mutate published-row-advance-offset '/^(thm ZpAdvance$/,/^(/s/BiSym n a selected/BiSym a n selected/' ZpAdvance
mutate published-row-advance-capacity '/^(thm ZpAdvance$/,/^(/s/BiSym (sizes a) size cap/BiSym (sizes i) size cap/' ZpAdvance
mutate bucket-peak-call '/^(thm ZoSound$/,/^(/s/addr slot pick last at counts sizes same/addr slot pick last at sizes counts same/' ZoSound
mutate published-row-commit-reload '/^(thm ZpCommit$/,/^(/s/(same j lt)/(same q lt)/' ZpCommit
mutate published-row-commit-before '/^(thm ZpCommit$/,/^(/s/idx ptr L scan F a count/idx ptr L scan H a count/' ZpCommit
mutate published-row-commit-after '/^(thm ZpCommit$/,/^(/s/size (scan G L) stride/size (scan M L) stride/' ZpCommit
mutate published-row-commit-room '/^(thm ZpCommit$/,/^(/s/room enough)/room valid)/' ZpCommit
mutate published-row-initial-heads '/^(thm ZpInitial$/,/^(/s/ZoZero idx ptr L F/ZoZero idx ptr L J/' ZpInitial
mutate published-row-initial-count '/^(thm ZpInitial$/,/^(/s/IaReady IaEight limit dc/IaReady IaEight limit bc/' ZpInitial
mutate published-row-initial-advance '/^(thm ZpInitial$/,/^(/s/ZpAdvance at counts sizes limit BiZ IaEight/ZpAdvance at counts sizes limit BiZ max/' ZpInitial
mutate published-row-miss-copy '/^(thm ZpMiss$/,/^(/s/(insert A H size/(insert A F size/' ZpMiss
mutate published-row-miss-metadata '/^(thm ZpMiss$/,/^(/s/H b ok l f$/H b ok f l/' ZpMiss
mutate published-row-miss-publish '/^(thm ZpMiss$/,/^(/s/(give q head cases)/(give a head cases)/' ZpMiss
mutate published-row-hit-result '/^(thm ZpHit$/,/^(/s/(hit v found/(hit x found/' ZpHit
mutate published-row-hit-slot '/^(thm ZpHit$/,/^(/s/(give q head/(give a head/' ZpHit
mutate published-row-promote-hit '/^(thm ZpPromote$/,/^(/s/fuel q b v head found/fuel q fuel v head found/' ZpPromote
mutate published-row-promote-miss '/^(thm ZpPromote$/,/^(/s/limit F H q A size/limit H F q A size/' ZpPromote
mutate published-row-promote-state '/^(thm ZpPromote$/,/^(/s/room before base reserve/room room base reserve/' ZpPromote
mutate published-row-stores-head '/^(thm ZpStores$/,/^(/s/(store (FxFive (idx t)))/(store q)/' ZpStores
mutate published-row-stores-type '/^(thm ZpStores$/,/^(/s/SzTail inj sep idx addr len max pick t v/SzTail inj sep idx addr len max pick v t/' ZpStores
mutate published-row-stores-counter '/^(thm ZpStores$/,/^(/s/ZbTick inj sep safe word idx max pick slot/ZbTick inj sep safe word idx max pick max/' ZpStores
mutate published-row-history-start '/^(thm ZpHistory$/,/^(/s/big origin) seed/small origin) seed/' ZpHistory
mutate published-row-history-payload '/^(thm ZpHistory$/,/^(/s/promote (word i) x y/promote (word i) y x/' ZpHistory
mutate published-row-history-input '/^(thm ZpHistory$/,/^(/s/old input larger ready/old input call ready/' ZpHistory
mutate published-row-reach-seed '/^(thm ZpReach$/,/^(/s/slot L max limit ptr origin/slot L limit max ptr origin/' ZpReach
mutate published-row-reach-target '/^(thm ZpReach$/,/^(/s/slot small big origin P/slot big small origin P/' ZpReach
mutate published-row-inputs-live '/^(thm ZpInputs$/,/^(/s/(use reached ok good known)/(use reached good ok known)/' ZpInputs
mutate published-row-inputs-decoder '/^(thm ZpInputs$/,/^(/s/input d built decode/input d built built/' ZpInputs
mutate published-row-call '/^(thm ZpSound$/,/^(/s/apart initialized h history/apart initialized origin history/' ZpSound
mutate internal-node-contracts-reachable '/^(thm ZqContracts$/,/^(/s/expand k x y F s G b v ready call/expand k x y G s F b v ready call/' ZqContracts
mutate internal-node-contracts-forward '/^(thm ZqContracts$/,/^(/s/stride frame valid actual ready/stride frame valid call ready/' ZqContracts
mutate internal-node-contracts-closure '/^(thm ZqContracts$/,/^(/s/closure k x y F s G b v ready run/closure k x y F s G b v ready actual/' ZqContracts
mutate internal-node-seed-entry '/^(thm ZqSeed$/,/^(/s/ZoEntry inj sep idx scan word pick max slot limit ceiling/ZoEntry inj sep idx scan word pick max slot ceiling limit/' ZqSeed
mutate internal-node-seed-length '/^(thm ZqSeed$/,/^(/s/ZkInitial key word idx addr len view/ZkInitial key word idx addr capacity view/' ZqSeed
mutate internal-node-seed-base '/^(thm ZqSeed$/,/^(/s/count mux slice separate apart good base entry/count mux slice separate apart good slice entry/' ZqSeed
mutate internal-node-seed-physical '/^(thm ZqSeed$/,/^(/s/count zero base physical/count zero base entry/' ZqSeed
mutate internal-node-seed-empty '/^(thm ZqSeed$/,/^(/s/bare origin limit ceiling ptr stride frame empty/bare origin limit ceiling ptr stride frame physical/' ZqSeed
mutate internal-node-seed-boot '/^(thm ZqSeed$/,/^(/s/bare origin limit ceiling ptr count zero stride frame seed/bare origin limit ceiling ptr count zero stride frame empty/' ZqSeed
mutate internal-node-seed-result '/^(thm ZqSeed$/,/^(/s/(left (ZkBoot key word view max slot/(right (ZkBoot key word view max slot/' ZqSeed
mutate internal-node-state-history '/^(thm ZqState$/,/^(/s/slot small small origin P/slot small big origin P/' ZqState
mutate internal-node-state-invariant '/^(thm ZqState$/,/^(/s/(right (lo h)/(left (lo h)/' ZqState
mutate internal-node-state-exit '/^(thm ZqState$/,/^(/s/(right (big k/(left (big k/' ZqState
mutate internal-node-state-call '/^(thm ZqState$/,/^(/s/(P G) call/(P G) before/' ZqState
mutate internal-node-state-arguments '/^(thm ZqState$/,/^(/s/room k x y F j G b v/room k y x F j G b v/' ZqState
mutate internal-node-state-apart '/^(thm ZqState$/,/^(/s/count normal law mux separate apart/count normal law mux separate init/' ZqState
mutate internal-node-state-zero '/^(thm ZqState$/,/^(/s/separate zero empty init/separate empty zero init/' ZqState
mutate internal-node-state-heap '/^(thm ZqState$/,/^(/s/h reached))))/origin reached))))/' ZqState
mutate internal-node-ceiling '/^(thm ZqBound$/,/^(/s/^        room)/        length)/' ZqBound
mutate internal-node-bound-origin '/^(thm ZqLift$/,/^(/s/word pick max slot L limit ptr origin at counts places sizes init/word pick max slot L limit ptr F at counts places sizes init/' ZqLift
mutate internal-node-valid '/^(thm ZqLift$/,/^(/s/bound valid bound/bound valid eq/' ZqLift
mutate internal-node-source '/^(thm ZqLift$/,/^(/s/apart init F ready/apart init G ready/' ZqLift
mutate internal-node-budget '/^(thm ZqLift$/,/^(/s/k x y F s G b v call state/k x y F b G s v call state/' ZqLift
mutate internal-node-issued '/^(thm ZqLift$/,/^(/s/(left joined (P G)/(right joined (P G)/' ZqLift
mutate internal-node-proof '/^(thm ZqSound$/,/^(/s/frame expand apart separate goal/frame fixed apart separate goal/' ZqSound
mutate metadata-run-max-take '/^(thm ZrMax$/,/^(/s/(give x onward/(give r onward/' ZrMax
mutate metadata-run-max-keep '/^(thm ZrMax$/,/^(/s/(give r onward/(give x onward/' ZrMax
mutate metadata-run-max-offset '/^(thm ZrMax$/,/^(/s/ZjMaxCase inj sep D len max idx i off r/ZjMaxCase inj sep D len max idx i i r/' ZrMax
mutate metadata-run-max-greater '/^(thm ZrMax$/,/^(/s/(pair test (CxOk (next x) H b end) gt accept)/(pair test (CxOk (next x) H b end) gt onward)/' ZrMax
mutate metadata-run-max-smaller '/^(thm ZrMax$/,/^(/s/(pair (Not test) (CxOk (next r) H b end) le accept)/(pair (Not test) (CxOk (next r) H b end) le onward)/' ZrMax
mutate metadata-run-get-value '/^(thm ZrGet$/,/^(/s/(give (H (D j)) onward/(give (H (D i)) onward/' ZrGet
mutate metadata-run-get-offset '/^(thm ZrGet$/,/^(/s/i off j next/i off i next/' ZrGet
mutate metadata-run-get-exit '/^(thm ZrGet$/,/^(/s/next H b end room/next H b ok room/' ZrGet
mutate metadata-run-lower-tag '/^(thm ZrLower$/,/^(/s/(word Pk10) back/(word Pk9) back/' ZrLower
mutate metadata-run-lower-bound '/^(thm ZrLower$/,/^(/s/(bound r)/(bound k)/' ZrLower
mutate metadata-run-lower-result '/^(thm ZrLower$/,/^(/s/next H b end v lowered/next H b end r lowered/' ZrLower
mutate metadata-run-dispatch-pi '/^(thm ZrDispatch$/,/^(/s/CxOkYes pi B (second B L) H b end hit/CxOkYes pi B (second B L) H b ok hit/' ZrDispatch
mutate metadata-run-dispatch-lam '/^(thm ZrDispatch$/,/^(/s/CxOkNo lam B (third B L) H b end pass/CxOkNo lam B (third B L) H b end skip/' ZrDispatch
mutate metadata-run-dispatch-app '/^(thm ZrDispatch$/,/^(/s/CxCase app binary/CxCase app leaf/' ZrDispatch
mutate metadata-run-dispatch-bind '/^(thm ZrDispatch$/,/^(/s/CxOkYes bind B L H b end hit next/CxOkYes bind B L H b end hit done/' ZrDispatch
mutate metadata-run-dispatch-leaf '/^(thm ZrDispatch$/,/^(/s/CxOkNo bind B L H b end other next/CxOkNo bind L B H b end other next/' ZrDispatch
mutate metadata-run-bind-value '/^(thm ZrChain$/,/^(/s/give w last/give v last/' ZrChain
mutate metadata-run-bind-exit '/^(thm ZrChain$/,/^(/s/resume next end accept/resume next ok accept/' ZrChain
mutate metadata-run-bind-first '/^(thm ZrChain$/,/^(/s/use u next/use v next/' ZrChain
mutate metadata-run-read-child '/^(thm ZrPair$/,/^(/s/get (ZgGet D len max (idx y)/get (ZgGet D len max (idx x)/' ZrPair
mutate metadata-run-loose-field '/^(thm ZrPair$/,/^(/s/get Pk3) lower)/get Pk4) lower)/' ZrPair
mutate metadata-run-free-field '/^(thm ZrPair$/,/^(/s/get Pk4) (compare Pk4)/get Pk3) (compare Pk4)/' ZrPair
mutate metadata-run-read-bound '/^(thm ZrPair$/,/^(/s/law Pk3/law Pk4/' ZrPair
mutate metadata-run-continue '/^(thm ZrPair$/,/^(/s/second (next l) end accept/second (next f) end accept/' ZrPair
mutate metadata-run-branch '/^(thm ZrMeta$/,/^(/s/ZrDispatch word k (pair cont) (cont u v)/ZrDispatch word k (pair cont) (cont v u)/' ZrMeta
mutate metadata-run-binary '/^(thm ZrMeta$/,/^(/s/give l f done/give u v done/' ZrMeta
mutate metadata-run-leaf '/^(thm ZrMeta$/,/^(/s/give u v done/give v u done/' ZrMeta
mutate metadata-run-prefix '/^(thm ZrMeta$/,/^(/s/both next end accept/both next ok accept/' ZrMeta
mutate metadata-run-assigns '/^(thm ZrMeta$/,/^(/s/end u v loose free/end v u loose free/' ZrMeta
mutate metadata-run-budget '/^(thm ZrExit$/,/^(/s/test U b w) done/test U c w) done/' ZrExit
mutate metadata-run-result '/^(thm ZrExit$/,/^(/s/test V n z/test V n v/' ZrExit
mutate metadata-run-link '/^(thm ZrPosted$/,/^(/s/CxRead ptr L q (store l f)/CxRead ptr L q (store f l)/' ZrPosted
mutate metadata-run-row '/^(thm ZrFields$/,/^(/s/run (P (ErStore k x y l f link)/run (P (ErStore k x y f l link)/' ZrFields
mutate metadata-run-publish '/^(thm ZrFields$/,/^(/s/(ok (CxPut pick M (ptr q) z) b z)/(ok M b z)/' ZrFields
mutate metadata-run-fields '/^(thm ZrPosted$/,/^(/s/give l f prefix lt/give f l prefix lt/' ZrPosted
mutate metadata-run-bucket '/^(thm ZrPosted$/,/^(/s/ZlEight pick (ErStore k x y l f (H (ptr q)))/ZlEight pick (ErStore k x y l f McZero)/' ZrPosted
mutate metadata-run-size '/^(thm ZrPosted$/,/^(/s/A a size H pushes/A a max H pushes/' ZrPosted
mutate metadata-run-hit '/^(thm ZrProject$/,/^(/s/ret P (hit q b v/ret P (hit q fuel v/' ZrProject
mutate metadata-run-miss '/^(thm ZrProject$/,/^(/s/size l f inRange base/size f l inRange base/' ZrProject
mutate metadata-run-arguments '/^(thm ZrProject$/,/^(/s/ZrPosted inj sep split word idx L ptr pick k x y/ZrPosted inj sep split word idx L ptr pick k y x/' ZrProject
mutate metadata-run-cutoff '/^(thm ZrProject$/,/^(/s/miss little prefix/miss inRange prefix/' ZrProject
mutate metadata-run-head '/^(thm ZrProject$/,/^(/s/U b (word a) head ret/H b (word a) head ret/' ZrProject
mutate metadata-run-history '/^(thm ZrLift$/,/^(/s/slot bare bare origin P seed stores/slot bare small origin P seed stores/' ZrLift
mutate metadata-run-project '/^(thm ZrLift$/,/^(/s/project tag u w H i U j z run/project tag w u H i U j z run/' ZrLift
mutate metadata-run-retain '/^(thm ZrLift$/,/^(/s/(P U) run$/(P U) (project tag u w H i U j z run)/' ZrLift
mutate metadata-run-promote '/^(thm ZrLift$/,/^(/s/(right (big tag u w H i U j z)/(left (big tag u w H i U j z)/' ZrLift
mutate metadata-run-origin '/^(thm ZrLift$/,/^(/s/ZqBound word pick max slot L limit ptr origin/ZqBound word pick max slot L limit ptr F/' ZrLift
mutate metadata-run-charge '/^(thm ZrLift$/,/^(/s/promote k x y F s G b v call state/promote k x y F b G s v call state/' ZrLift
mutate metadata-run-convert '/^(thm ZrSound$/,/^(/s/apart initialized convert/apart initialized boot/' ZrSound
mutate lookup-run-sum '/^(thm ZsAt$/,/^(/s/p j actual sum result/p j sum actual result/' ZsAt
mutate lookup-run-continuation '/^(thm ZsAt$/,/^(/s/(read p) room next/(read p) next room/' ZsAt
mutate lookup-run-one '/^(thm ZsOne$/,/^(/s/ZsAt inj sep data len max i Pk1 (BiS i)/ZsAt inj sep data len max i Pk1 i/' ZsOne
mutate lookup-run-two '/^(thm ZsTwo$/,/^(/s/ZsAt inj sep data len max i Pk2/ZsAt inj sep data len max i Pk1/' ZsTwo
mutate lookup-run-seven '/^(thm ZsSeven$/,/^(/s/ZsAt inj sep data len max i Pk7 (BiS (FsSix i))/ZsAt inj sep data len max i Pk7 (FsSix i)/' ZsSeven
mutate lookup-run-fields '/^(thm ZsHere$/,/^(/s/first second tag left right/first second tag right left/' ZsHere
mutate lookup-run-match '/^(thm ZsHere$/,/^(/s/hit p (ZiHere/hit k (ZiHere/' ZsHere
mutate lookup-run-empty '/^(thm ZsStop$/,/^(/s/ZiZero D a max idx k x y F p empty/ZiZero D a max idx k x y F McZero empty/' ZsStop
mutate lookup-run-miss '/^(thm ZsStop$/,/^(/s/F p empty) run/F p empty) empty/' ZsStop
mutate lookup-run-link '/^(thm ZsHop$/,/^(/s/hit v (ZiPrior/hit p (ZiPrior/' ZsHop
mutate lookup-run-skip '/^(thm ZsHop$/,/^(/s/ZiMore D a max idx k x y F p/ZiMore D a max idx k x y F (F (D t))/' ZsHop
mutate lookup-run-reject '/^(thm ZsReject$/,/^(/s/ZsSeven inj sep D a max i/ZsSeven inj sep D a max a/' ZsReject
mutate lookup-run-stop '/^(thm ZsStep$/,/^(/s/ZsStop D a max idx k x y F b ok miss p/ZsStop D a max idx k x y F b ok miss k/' ZsStep
mutate lookup-run-tag '/^(thm ZsStep$/,/^(/s/CxRead D a i tag/CxRead D a j tag/' ZsStep
mutate lookup-run-left '/^(thm ZsStep$/,/^(/s/ZsOne inj sep D a max i left/ZsOne inj sep D a max i right/' ZsStep
mutate lookup-run-right '/^(thm ZsStep$/,/^(/s/ZsTwo inj sep D a max i right/ZsTwo inj sep D a max j right/' ZsStep
mutate lookup-run-compare '/^(thm ZsStep$/,/^(/s/firstRoom secondRoom same yes/secondRoom firstRoom same yes/' ZsStep
mutate lookup-run-mismatch '/^(thm ZsStep$/,/^(/s/r same firstRoom yes secondRoom bad/r same firstRoom yes firstRoom bad/' ZsStep
mutate lookup-run-induction '/^(thm ZsLoop$/,/^(/s/ZsStep inj sep D a max idx k x y/ZsStep inj sep D a max idx k y x/' ZsLoop
mutate lookup-run-found '/^(thm ZsRun$/,/^(/s/F p v miss b ok/F p p miss b ok/' ZsRun
mutate lookup-run-scan '/^(thm ZsRun$/,/^(/s/F p miss b ok/F k miss b ok/' ZsRun
mutate lookup-run-result '/^(thm ZsResult$/,/^(/s/(BiRefl q) (BiRefl b)/(BiRefl b) (BiRefl q)/' ZsResult
mutate lookup-run-guard '/^(thm ZsCheck$/,/^(/s/(give q (CxOkYes test (body (ZhAt q b))/(give q (CxOkYes test (body (ZhAt b b))/' ZsCheck
mutate lookup-run-branch '/^(thm ZsBranch$/,/^(/s/(give q (CxOkNo test/(give q (CxOkYes test/' ZsBranch
mutate lookup-run-calc '/^(thm ZsCalc$/,/^(/s/CxOkCalc op x y z/CxOkCalc op y x z/' ZsCalc
mutate lookup-run-rem '/^(thm ZsRem$/,/^(/s/ZsCalc ZcMod x y use take/ZsCalc ZcDiv x y use take/' ZsRem
mutate lookup-run-fold '/^(thm ZsFold$/,/^(/s/ZsCalc CxDiff max r fits/ZsCalc CxDiff max m fits/' ZsFold
mutate lookup-run-alpha '/^(thm ZsPrefix$/,/^(/s/ZsFold max alpha L (idx k) (idx x) more/ZsFold max beta L (idx k) (idx x) more/' ZsPrefix
mutate lookup-run-beta '/^(thm ZsPrefix$/,/^(/s/ZsFold max beta L u (idx y) last/ZsFold max beta L u (idx x) last/' ZsPrefix
mutate lookup-run-debit '/^(thm ZsPrefix$/,/^(/s/CxOkSub max fuel Pk1 b/CxOkSub max fuel Pk1 fuel/' ZsPrefix
mutate lookup-run-address '/^(thm ZsLookup$/,/^(/s/(let p (F (ptr q))/(let p (F (D q))/' ZsLookup
mutate lookup-run-range '/^(thm ZsLookup$/,/^(/s/CxRead ptr L q loop F b ok/CxRead ptr L L loop F b ok/' ZsLookup
mutate lookup-run-labels '/^(thm ZsLookup$/,/^(/s/ZsLoop inj sep D a max idx k x y/ZsLoop inj sep D a max idx k y x/' ZsLookup
mutate lookup-run-load '/^(thm ZsSearch$/,/^(/s/CxOkGet ptr L q/CxOkGet ptr L L/' ZsSearch
mutate lookup-run-path '/^(thm ZsSearch$/,/^(/s/ok miss (F (ptr q)) path/ok miss (F (D q)) path/' ZsSearch
mutate lookup-run-charge '/^(thm ZsProject$/,/^(/s/next F fuel ok run R/next F cost ok run R/' ZsProject
mutate lookup-run-bucket '/^(thm ZsProject$/,/^(/s/(miss q) ptr L q tail R/(miss q) ptr L b tail R/' ZsProject
mutate lookup-run-hit '/^(thm ZsProject$/,/^(/s/(hit q b v head)/(hit q b out head)/' ZsProject
mutate lookup-run-cutoff '/^(thm ZsProject$/,/^(/s/CxProceed (BiLt a cutoff)/CxProceed (BiLt b cutoff)/' ZsProject
mutate lookup-run-reserve '/^(thm ZsProject$/,/^(/s/insert q b H A size head/insert q b F A size head/' ZsProject
mutate lookup-run-apart '/^(thm ZsProject$/,/^(/s/reserve start cap apart missed push/reserve start cap missed apart push/' ZsProject
mutate lookup-run-index '/^(thm ZsExecute$/,/^(/s/ZhThen max alpha beta L idx k x y/ZhThen max alpha beta L idx k y x/' ZsExecute
mutate lookup-run-budget '/^(thm ZsExecute$/,/^(/s/ZsSearch D a max idx k x y F b ok/ZsSearch D a max idx k x y F fuel ok/' ZsExecute
mutate lookup-run-return '/^(thm ZsExecute$/,/^(/s/(yes v found done)/(yes out found done)/' ZsExecute
mutate lookup-run-grow '/^(thm ZsExecute$/,/^(/s/give H A size base moved/give F A size base moved/' ZsExecute
mutate lookup-run-transfer '/^(thm ZsConvert$/,/^(/s/cost out run/cost k run/' ZsConvert
mutate lookup-run-convert '/^(thm ZsSound$/,/^(/s/apart initialized convert/apart initialized boot/' ZsSound
mutate slots-run-addition '/^(thm ZtGuard$/,/^(/s/PdNext BiS a Pk7/PdNext BiS a Pk6/' ZtGuard
mutate slots-run-sum '/^(thm ZtGuard$/,/^(/s/sum eight/eight sum/' ZtGuard
mutate slots-run-carry '/^(thm ZtGuard$/,/^(/s/BiUp (BlP8 n) m/BiUp (BlP8 n) r/' ZtGuard
mutate slots-run-mul '/^(thm ZtHaMul$/,/^(/s/(inj i Pk1 eq)/(inj i BiZ eq)/' ZtHaMul
mutate slots-run-mono '/^(thm ZtHaMono$/,/^(/s/NsShift i b z plus/NsShift i i z plus/' ZtHaMono
mutate slots-run-remainder '/^(thm ZtHalf$/,/^(/s/BiDown inj r Pk1 small/BiDown inj r BiZ small/' ZtHalf
mutate slots-run-odd '/^(thm ZtHalf$/,/^(/s/BiUp limit (BiS p) upper/BiUp limit p upper/' ZtHalf
mutate slots-run-bound '/^(thm ZtHalf$/,/^(/s/NsShift half half p doubled/NsShift half cap p doubled/' ZtHalf
mutate slots-run-half '/^(thm ZtSelected$/,/^(/s/ZtHalf inj sep cap limit half t/ZtHalf inj sep cap limit t half/' ZtSelected
mutate slots-run-double '/^(thm ZtSelected$/,/^(/s/PdTotal BiS cap cap nat/PdTotal BiS need cap nat/' ZtSelected
mutate slots-run-overflow '/^(thm ZtSelected$/,/^(/s/(above high)/(above low)/' ZtSelected
mutate slots-run-capacity '/^(thm ZtSelected$/,/^(/s/choose t plus (below low)/choose cap plus (below low)/' ZtSelected
mutate slots-run-request '/^(thm ZtSelected$/,/^(/s/(BiUp t need enough)/(BiUp need t enough)/' ZtSelected
mutate slots-run-selected '/^(thm ZtGrown$/,/^(/s/repeat (BiEq size) (BiRefl size)/repeat (BiEq size) (BiRefl cap)/' ZtGrown
mutate slots-run-heap '/^(thm ZtGrown$/,/^(/s/give H A size/give F A size/' ZtGrown
mutate slots-run-buffer '/^(thm ZtGrown$/,/^(/s/give H A size/give H D size/' ZtGrown
mutate slots-run-choice '/^(thm ZtGrown$/,/^(/s/use twice sum exact/use cap sum exact/' ZtGrown
mutate slots-run-reuse '/^(thm ZtReuse$/,/^(/s/P D F) h) (BiRefl cap)/P D F) h) (BiRefl need)/' ZtReuse
mutate slots-run-guard '/^(thm ZtReserved$/,/^(/s/ZtGuard inj sep a limit room need/ZtGuard inj sep a limit need room/' ZtReserved
mutate slots-run-stay '/^(thm ZtReserved$/,/^(/s/give F D cap (ZtReuse/give F D end (ZtReuse/' ZtReserved
mutate slots-run-move '/^(thm ZtReserved$/,/^(/s/twice bound short plus chosen R give/twice bound short plus chosen R chosen/' ZtReserved
mutate slots-run-separate '/^(thm ZtInserted$/,/^(/s/end size live enough/end size enough live/' ZtInserted
mutate slots-run-schedule '/^(thm ZtInserted$/,/^(/s/size base reserved start length/size base reserved length start/' ZtInserted
mutate slots-run-search '/^(thm ZtLookup$/,/^(/s/(miss T) ptr L q bound/(miss T) ptr L L bound/' ZtLookup
mutate slots-run-cutoff '/^(thm ZtLookup$/,/^(/s/CxProceed test S F b ok tail/CxProceed test T F b ok tail/' ZtLookup
mutate slots-run-replace '/^(thm ZtLookup$/,/^(/s/(replace body)/body/' ZtLookup
mutate slots-run-branch '/^(thm ZtProject$/,/^(/s/ptr L q cutoff (S q) (T q)/ptr L q cutoff (T q) (S q)/' ZtProject
mutate slots-run-resume '/^(thm ZtProject$/,/^(/s/F fuel ok (bucket T) head/F b ok (bucket T) head/' ZtProject
mutate slots-run-convert '/^(thm ZtConvert$/,/^(/s/cost out run/cost k run/' ZtConvert
mutate slots-run-history '/^(thm ZtSound$/,/^(/s/apart initialized convert/apart initialized boot/' ZtSound
mutate live-copy-observed '/^(thm ZuFrame$/,/^(/s/(hf q keep) (fg q keep)/(fg q keep) (hf q keep)/' ZuFrame
mutate live-copy-apart '/^(thm ZuFrame$/,/^(/s/(apart i high q keep)/(apart i low q keep)/' ZuFrame
mutate live-copy-address '/^(thm ZuFrame$/,/^(/s/CxReadOther pick V (A i)/CxReadOther pick V (A a)/' ZuFrame
mutate live-copy-build '/^(thm ZuMove$/,/^(/s/ZiBuild D A pick G/ZiBuild A D pick G/' ZuMove
mutate live-copy-separation '/^(thm ZuMove$/,/^(/s/disjoint i j (BiTrans/disjoint j i (BiTrans/' ZuMove
mutate live-copy-destination '/^(thm ZuMove$/,/^(/s/give J (inr/give G (inr/' ZuMove
mutate live-copy-prefix '/^(thm ZuCells$/,/^(/s/(first i live)/(source i live)/' ZuCells
mutate live-copy-direction '/^(thm ZuCells$/,/^(/s/(source i live) (second i live)/(second i live) (source i live)/' ZuCells
mutate live-copy-layout '/^(thm ZuModel$/,/^(/s/ZuMove D A pick G a/ZuMove D A pick F a/' ZuModel
mutate live-copy-physical '/^(thm ZuModel$/,/^(/s/ZuCells D A a F G H J/ZuCells D A a F G J H/' ZuModel
mutate live-copy-frame '/^(thm ZuModel$/,/^(/s/mux apart other frame writes/mux apart frame other writes/' ZuModel
mutate live-copy-effect '/^(thm ZuGrow$/,/^(/s/ZuModel inj sep live D A pick a F G H/ZuModel inj sep live D A pick a F H G/' ZuGrow
mutate live-copy-base '/^(thm ZuGrow$/,/^(/s/give J A moved/give J D moved/' ZuGrow
mutate live-copy-witness '/^(thm ZuGrow$/,/^(/s/observe H same ready/observe J same ready/' ZuGrow
mutate live-copy-first '/^(thm ZuSelectCase$/,/^(/s/(first x)/x/' ZuSelectCase
mutate live-copy-second '/^(thm ZuSelectCase$/,/^(/s/(second y)/y/' ZuSelectCase
mutate live-copy-double '/^(thm ZuSelect$/,/^(/s/(advance t) (advance need)/(advance need) (advance t)/' ZuSelect
mutate live-copy-exact '/^(thm ZuSelect$/,/^(/s/(advance need) double path/(advance cap) double path/' ZuSelect
mutate live-copy-half '/^(thm ZuSelect$/,/^(/s/give h nat div/give limit nat div/' ZuSelect
mutate live-copy-room '/^(thm ZuContinue$/,/^(/s/give room need diff fit sum/give need room diff fit sum/' ZuContinue
mutate live-copy-growth '/^(thm ZuContinue$/,/^(/s/ZuSelect need cap limit before after grow/ZuSelect cap need limit before after grow/' ZuContinue
mutate live-copy-reuse '/^(thm ZuReserved$/,/^(/s/next F before ready/next G before ready/' ZuReserved
mutate live-copy-size '/^(thm ZuReserved$/,/^(/s/give H J A size reserve enough view ready/give H J A cap reserve enough view ready/' ZuReserved
mutate live-copy-related '/^(thm ZuReserved$/,/^(/s/give H J A size reserve enough view ready/give J H A size reserve enough view ready/' ZuReserved
mutate live-copy-now '/^(thm ZuPut$/,/^(/s/CxReadNow pick G (A a)/CxReadNow pick F (A a)/' ZuPut
mutate live-copy-previous '/^(thm ZuPut$/,/^(/s/BiDown inj i a lt/BiDown inj a i lt/' ZuPut
mutate live-copy-other '/^(thm ZuPut$/,/^(/s/CxReadOther pick G (A a)/CxReadOther pick G (A q)/' ZuPut
mutate live-copy-cache '/^(thm ZuEight$/,/^(/s/pick U5 V5 (r Rw5)/pick U5 V5 (r Ic4)/' ZuEight
mutate live-copy-link '/^(thm ZuEight$/,/^(/s/pick U7 V7 (r Rw7)/pick U7 V6 (r Rw7)/' ZuEight
mutate live-copy-return '/^(thm ZuEight$/,/^(/s/(apart h l7) p7/(apart h l7) p6/' ZuEight
mutate live-copy-bounds '/^(thm ZuSequence$/,/^(/s/ZlBounds pick r K A a size F run/ZlBounds pick r K A a size G run/' ZuSequence
mutate live-copy-logical '/^(thm ZuSequence$/,/^(/s/ZlRun pick r Q A a size G enough/ZlRun pick r Q A a size F enough/' ZuSequence
mutate live-copy-finish '/^(thm ZuSequence$/,/^(/s/give M (ZuEight/give J (ZuEight/' ZuSequence
mutate live-copy-capacity '/^(thm ZuAppend$/,/^(/s/G stage cap limit length capacity/G stage cap limit capacity length/' ZuAppend
mutate live-copy-push '/^(thm ZuAppend$/,/^(/s/live A a pick H J r size K/live A a pick J H r size K/' ZuAppend
mutate live-copy-reserve '/^(thm ZuAppend$/,/^(/s/give A size J reserved/give A size H reserved/' ZuAppend
mutate physical-node-condition '/^(thm ZvIf$/,/^(/s/pass (yes taken)/pass (no taken)/' ZvIf
mutate physical-node-trap '/^(thm ZvCheck$/,/^(/s/test S T CxTrap/test T S CxTrap/' ZvCheck
mutate physical-node-operand '/^(thm ZvCalc$/,/^(/s/CxOkCalc op x y i/CxOkCalc op y x i/' ZvCalc
mutate physical-node-difference '/^(thm ZvSub$/,/^(/s/CxDiff x y S T step/CxDiff y x S T step/' ZvSub
mutate physical-node-addition '/^(thm ZvAdd$/,/^(/s/PdPlus x y S T step/PdPlus y x S T step/' ZvAdd
mutate physical-node-read '/^(thm ZvRead$/,/^(/s/step (F (D i)) next/step (G (D i)) next/' ZvRead
mutate physical-node-offset '/^(thm ZvField$/,/^(/s/ok end max i off/ok end max off i/' ZvField
mutate physical-node-dispatch '/^(thm ZvDispatch$/,/^(/s/branch pi A B/branch lam A B/' ZvDispatch
mutate physical-node-local '/^(thm ZvLocal$/,/^(/s/binary (leaf f)/binary (leaf x)/' ZvLocal
mutate physical-node-tags '/^(thm ZvTags$/,/^(/s/(add nextA) (add nextB)/(add nextB) (add nextA)/' ZvTags
mutate physical-node-lower '/^(thm ZvLower$/,/^(/s/(carry (word n))/(carry r)/' ZvLower
mutate physical-node-maximum '/^(thm ZvMax$/,/^(/s/i off S T copy carry/i off T S copy carry/' ZvMax
mutate physical-node-pair '/^(thm ZvPair$/,/^(/s/(idx y) Pk3 (first S)/(idx x) Pk3 (first S)/' ZvPair
mutate physical-node-publish '/^(thm ZvPublish$/,/^(/s/carry u (other u active)/carry q (other u active)/' ZvPublish
mutate physical-node-stored '/^(thm ZvSequence$/,/^(/s/give (CxPut pick M (ptr q) z)/give (CxPut pick J (ptr q) z)/' ZvSequence
mutate physical-node-children '/^(thm ZvMeta$/,/^(/s/idx k x y S T copy step/idx k y x S T copy step/' ZvMeta
mutate physical-node-link '/^(thm ZvLink$/,/^(/s/ErStore k x y l f link) size mux/ErStore k x y l f z) size mux/' ZvLink
mutate physical-node-push '/^(thm ZvPush$/,/^(/s/q (word a) b ok k x y size/q (word max) b ok k x y size/' ZvPush
mutate physical-node-probe '/^(thm ZvProbe$/,/^(/s/field Pk7 again again/field Pk2 again again/' ZvProbe
mutate physical-node-loop '/^(thm ZvLoop$/,/^(/s/step q (ZvProbe/step p (ZvProbe/' ZvLoop
mutate physical-node-modulus '/^(thm ZvRem$/,/^(/s/ZcMod x y S T step/ZcMod y x S T step/' ZvRem
mutate physical-node-product '/^(thm ZvTimes$/,/^(/s/ZcDiv max y (bound S)/ZcDiv max x (bound S)/' ZvTimes
mutate physical-node-fold '/^(thm ZvFold$/,/^(/s/ZvAdd F G b ok end max m r/ZvAdd F G b ok end max r m/' ZvFold
mutate physical-node-debit '/^(thm ZvHead$/,/^(/s/(step q b)/(step q fuel)/' ZvHead
mutate physical-node-saved '/^(thm ZvOnce$/,/^(/s/ErStore k x y l f (J (ptr q))/ErStore k x y l f (J (ptr L))/' ZvOnce
mutate physical-node-path '/^(thm ZvPath$/,/^(/s/(heads q)/(heads L)/' ZvPath
mutate physical-node-view '/^(thm ZvView$/,/^(/s/same i lt) read/same n lt) read/' ZvView
mutate physical-node-length '/^(thm ZvLength$/,/^(/s/BiZ stride rows (BiSelf BiZ)/BiZ stride rows (BiSelf n)/' ZvLength
mutate physical-node-commit '/^(thm ZvCommit$/,/^(/s/base length offset same/target length offset same/' ZvCommit
mutate physical-node-half '/^(thm ZvSelected$/,/^(/s/send h nat div way/send cap nat div way/' ZvSelected
mutate physical-node-twice '/^(thm ZvSelected$/,/^(/s/use t sum which/use need sum which/' ZvSelected
mutate physical-node-chosen '/^(thm ZvSelected$/,/^(/s/give t ready/give need ready/' ZvSelected
mutate physical-node-reuse '/^(thm ZvReplay$/,/^(/s/give G D cap ready/give G D need ready/' ZvReplay
mutate physical-node-copy '/^(thm ZvReplay$/,/^(/s/send J A moved next/send J D moved next/' ZvReplay
mutate physical-node-room '/^(thm ZvReplay$/,/^(/s/use room need diff/use need room diff/' ZvReplay
mutate physical-node-pinned '/^(thm ZvReserve$/,/^(/s/(P H B n) (P J A size)/(P H B n) (P G A size)/' ZvReserve
mutate physical-node-limit '/^(thm ZvReserve$/,/^(/s/cap limit pinned nat fixed/limit cap pinned nat fixed/' ZvReserve
mutate physical-node-both '/^(thm ZvReserve$/,/^(/s/(Q X C m)/(Q G C m)/' ZvReserve
mutate physical-node-scan '/^(thm ZvScan$/,/^(/s/ZoStable idx ptr L G F/ZoStable idx ptr L F G/' ZvScan
mutate physical-node-head '/^(thm ZvScan$/,/^(/s/same (ptr j)/same (ptr L)/' ZvScan
mutate physical-node-identity '/^(thm ZvIdentity$/,/^(/s/(RwId (F (A i)))/(RwId (F i))/' ZvIdentity
mutate physical-node-choose '/^(thm ZvChoose$/,/^(/s/give H J A size reserve/give J H A size reserve/' ZvChoose
mutate physical-node-buffer '/^(thm ZvClose$/,/^(/s/give (use J A size R)/give (use G A size R)/' ZvClose
mutate physical-node-close '/^(thm ZvClose$/,/^(/s/base start count apart push/base start start apart push/' ZvClose
mutate physical-node-return '/^(thm ZvReturn$/,/^(/s/q b G fuel end next moved/q b F fuel end next moved/' ZvReturn
mutate physical-node-miss-index '/^(thm ZvReturn$/,/^(/s/(miss q) ptr L q/(miss L) ptr L q/' ZvReturn
mutate physical-node-opened '/^(thm ZvOpened$/,/^(/s/give J A size r H valid/give G A size r H valid/' ZvOpened
mutate physical-node-apart '/^(thm ZvOpened$/,/^(/s/apart i lt (ptr j)/apart i lt (ptr L)/' ZvOpened
mutate physical-node-miss '/^(thm ZvMiss$/,/^(/s/give H U after view done checked/give H G after view done checked/' ZvMiss
mutate physical-node-hit '/^(thm ZvRun$/,/^(/s/give F G b v state/give F F b v state/' ZvRun
mutate physical-node-cutoff '/^(thm ZvRun$/,/^(/s/test (copy q) CxNone G b end low checked/test (copy q) CxNone F b end low checked/' ZvRun
mutate physical-node-descriptor '/^(thm ZvDescriptor$/,/^(/s/(K (places n) (at/(K (places L) (at/' ZvDescriptor
mutate physical-node-node '/^(thm ZvNode$/,/^(/s/sizes F G atKey peak run/sizes G F atKey peak run/' ZvNode
mutate physical-node-exit '/^(thm ZvNode$/,/^(/s/send U after view logical/send G after view logical/' ZvNode
mutate physical-node-slot '/^(thm ZvSlot$/,/^(/s/ZvPublish live D a F G pick i v/ZvPublish live D a F G pick a v/' ZvSlot
mutate physical-node-word '/^(thm ZvIncr$/,/^(/s/ZvSlot live D a F G pick slot (word j)/ZvSlot live D a F G pick slot (word old)/' ZvIncr
mutate physical-node-reload '/^(thm ZvIncr$/,/^(/s/read M U updated/read F G view/' ZvIncr
mutate physical-node-carry '/^(thm ZvCarry$/,/^(/s/give U reached/give G reached/' ZvCarry
mutate physical-node-input '/^(thm ZvInput$/,/^(/s/same (McWordEq x)/same (McWordEq y)/' ZvInput
mutate physical-node-tick '/^(thm ZvTick$/,/^(/s/valid (tick G b U c w/valid (tick G b H c w/' ZvTick
mutate physical-node-store '/^(thm ZvStore$/,/^(/s/CxOkAdd max i off room j twice/CxOkAdd max i off room i twice/' ZvStore
mutate physical-node-edit '/^(thm ZvEdit$/,/^(/s/pick max i Pk5 v b exit cost out view run/pick max i Pk6 v b exit cost out view run/' ZvEdit
mutate physical-node-closed '/^(thm ZvEdit$/,/^(/s/(copied c lt/(copied j lt/' ZvEdit
mutate physical-node-change '/^(thm ZvChange$/,/^(/s/F G command peak edit/G F command peak edit/' ZvChange
mutate physical-node-seen '/^(thm ZvChange$/,/^(/s/target source step ready/source target step ready/' ZvChange
mutate physical-node-issue '/^(thm ZvIssue$/,/^(/s/syntax prior checked call ready/syntax prior checked run ready/' ZvIssue
mutate physical-node-fresh '/^(thm ZvIssue$/,/^(/s/frame slot active/frame b active/' ZvIssue
mutate physical-node-history '/^(thm ZvHistory$/,/^(/s/history paired seed/history hi seed/' ZvHistory
mutate physical-node-initial '/^(thm ZvHistory$/,/^(/s/(len origin) origin/(last origin) origin/' ZvHistory
mutate physical-node-physical '/^(thm ZvHistory$/,/^(/s/actual bare origin state/bare actual origin state/' ZvHistory
mutate guarded-read-address '/^(thm ZwRead$/,/^(/s/sizes F G atKey peak run/sizes G F atKey peak run/' ZwRead
mutate guarded-read-bound '/^(thm ZwRead$/,/^(/s/max i off S T/i max off S T/' ZwRead
mutate guarded-read-output '/^(thm ZwResult$/,/^(/s/(P U c w)/(P H c w)/' ZwResult
mutate guarded-read-slot '/^(thm ZwCall$/,/^(/s/frame slot active/frame b active/' ZwCall
mutate guarded-read-older '/^(thm ZwCall$/,/^(/s/use ready syntax prior checked node/use ready syntax prior checked run/' ZwCall
mutate guarded-read-return '/^(thm ZwCall$/,/^(/s/give U after post/give G after post/' ZwCall
mutate guarded-read-source '/^(thm ZwFollow$/,/^(/s/histories F input R/histories H input R/' ZwFollow
mutate guarded-read-guard '/^(thm ZwFollow$/,/^(/s/valid before translate call R/valid before translate run R/' ZwFollow
mutate guarded-read-reach '/^(thm ZwFollow$/,/^(/s/G b U c w ready logical/G b H c w ready logical/' ZwFollow
mutate guarded-read-read '/^(thm ZwFollow$/,/^(/s/H U c max (idx w) off z/H U c max (idx x) off z/' ZwFollow
mutate replace-heaps-exit '/^(thm ZyExit$/,/^(/s/send Y paired run/send X paired run/' ZyExit
mutate replace-heaps-memory '/^(thm ZyMemory$/,/^(/s/sizes G F atKey/sizes F G atKey/' ZyMemory
mutate replace-heaps-scan '/^(thm ZyMemory$/,/^(/s/count natural law heads/count natural law count/' ZyMemory
mutate replace-heaps-reach '/^(thm ZyGuard$/,/^(/s/G b U c w ready logical/G b H c w ready logical/' ZyGuard
mutate replace-heaps-guard '/^(thm ZyGuard$/,/^(/s/valid same translate call P/valid same translate closed P/' ZyGuard
mutate replace-heaps-reuse '/^(thm ZyFinish$/,/^(/s/G b H c w F G b t paired/G b H c w F G c t paired/' ZyFinish
mutate replace-heaps-new '/^(thm ZyFinish$/,/^(/s/nodes k u v F b H c w/nodes k v u F b H c w/' ZyFinish
mutate replace-heaps-skip '/^(thm ZyWalk$/,/^(/s/skip short/skip pairFG/' ZyWalk
mutate replace-heaps-match '/^(thm ZyWalk$/,/^(/s/handled G pairFG/handled F pairFG/' ZyWalk
mutate replace-heaps-depth '/^(thm ZyWalk$/,/^(/s/children y a (s i) close/children y a i close/' ZyWalk
mutate replace-heaps-first '/^(thm ZyWalk$/,/^(/s/first G pairFG/first F pairFG/' ZyWalk
mutate replace-heaps-second '/^(thm ZyWalk$/,/^(/s/second M pairUM/second G pairFG/' ZyWalk
mutate replace-heaps-join '/^(thm ZyWalk$/,/^(/s/V m H c w finish N pairVN/V r H c w finish N pairVN/' ZyWalk
mutate replace-heaps-binary '/^(thm ZyWalk$/,/^(/s/rightWord bound/rightWord choice/' ZyWalk
mutate replace-heaps-induct '/^(thm ZyInduct$/,/^(/s/advance rec big ih/advance big rec ih/' ZyInduct
mutate replace-heaps-grow '/^(thm ZyInduct$/,/^(/s/KzGrow logical/KzGrow physical/' ZyInduct
mutate replace-heaps-depth-word '/^(thm ZyMake$/,/^(/s/nodes (word Pk2) v (word BiZ)/nodes (word Pk2) (word BiZ) v/' ZyMake
mutate replace-heaps-bound-word '/^(thm ZyMake$/,/^(/s/give v depth replayed/give w depth replayed/' ZyMake
mutate replace-heaps-loose '/^(thm ZyStep$/,/^(/s/copy q valid/copy j valid/' ZyStep
mutate replace-heaps-operand '/^(thm ZyStep$/,/^(/s/nodes children answer (copy e)/nodes children answer (copy h)/' ZyStep
mutate replace-heaps-mode '/^(thm ZyStep$/,/^(/s/send mid q mode credit/send mid q credit mode/' ZyStep
mutate replace-heaps-local '/^(thm ZyClosing$/,/^(/s/copy o local/copy h local/' ZyClosing
mutate replace-heaps-local-bound '/^(thm ZyClosing$/,/^(/s/move o local/move h arg/' ZyClosing
mutate replace-heaps-free '/^(thm ZyClosing$/,/^(/s/move q valid/move j tag/' ZyClosing
mutate replace-heaps-open-tree '/^(thm ZyTree$/,/^(/s/small large reads nodes/large small reads nodes/' ZyTree
mutate replace-heaps-close-tree '/^(thm ZyClose$/,/^(/s/small large reads nodes/large small reads nodes/' ZyClose
mutate replace-heaps-wrap-len '/^(thm ZyWrapper$/,/^(/s/sizes (BiLt j) live/sizes (BiLt p) live/' ZyWrapper
mutate replace-heaps-wrap-body '/^(thm ZyWrapper$/,/^(/s/fetch (idx y) JxBody/fetch (idx x) JxBody/' ZyWrapper
mutate replace-heaps-wrap-arg '/^(thm ZyWrapper$/,/^(/s/fetch (idx x) JxArg/fetch (idx y) JxArg/' ZyWrapper
mutate replace-heaps-wrap-call '/^(thm ZyWrapper$/,/^(/s/replace y x JxStart/replace x y JxStart/' ZyWrapper
mutate replace-heaps-wrap-budget '/^(thm ZyWrapper$/,/^(/s/wrap Y j v sent/wrap Y b v sent/' ZyWrapper
mutate replace-heaps-local-mode '/^(thm ZyTail$/,/^(/s/repl t a LxStart LxClose/repl t a LxStart LxStart/' ZyTail
mutate replace-heaps-pi '/^(thm ZyTail$/,/^(/s/nodes pi x z X j/nodes pi z x X j/' ZyTail
mutate replace-heaps-pi-heap '/^(thm ZyTail$/,/^(/s/made Y middle P/made G paired P/' ZyTail
mutate replace-heaps-pi-budget '/^(thm ZyTail$/,/^(/s/use Y j z logical built/use Y b z logical built/' ZyTail
mutate replace-heaps-prior '/^(thm ZyStart$/,/^(/s/histories F prior P/histories H prior P/' ZyStart
mutate replace-heaps-logical '/^(thm ZyStart$/,/^(/s/step reads nodes F b H c w run G paired/step reads nodes F b H c w run F paired/' ZyStart
mutate replace-heaps-after '/^(thm ZyStart$/,/^(/s/H U c max (idx w) off z/H G c max (idx w) off z/' ZyStart
mutate replace-heaps-open '/^(thm ZyOpen$/,/^(/s/small large y x reads/small large x y reads/' ZyOpen
mutate replace-heaps-tail '/^(thm ZyLambda$/,/^(/s/source target x t a nodes/source target t x a nodes/' ZyLambda
mutate physical-lambda-domain '/^(thm ZaaInputMove$/,/^(/s/move (ZaaInput D d x t a under i)/move (ZaaInput D d t x a under i)/' ZaaInputMove
mutate physical-lambda-local '/^(thm ZaaInputMove$/,/^(/s/move (ZaaInput D d x t a under i)/move (ZaaInput D d x t t under i)/' ZaaInputMove
mutate physical-lambda-post '/^(thm ZaaObserve$/,/^(/s/holds (view G) T/holds (view F) T/' ZaaObserve
mutate physical-lambda-entry '/^(thm ZaaObserve$/,/^(/s/holds S (view H)/holds S (view U)/' ZaaObserve
mutate physical-lambda-slot '/^(thm ZaaLoose$/,/^(/s/copy q bound/copy (idx t) bound/' ZaaLoose
mutate physical-lambda-read '/^(thm ZaaLoose$/,/^(/s/reads F G paired/reads G F paired/' ZaaLoose
mutate physical-lambda-context '/^(thm ZaaCarry$/,/^(/s/F G before input/G F before input/' ZaaCarry
mutate physical-lambda-result '/^(thm ZaaCarry$/,/^(/s/F G H U before after/F G U H before after/' ZaaCarry
mutate physical-lambda-fresh '/^(thm ZaaCarry$/,/^(/s/quote S a/quote S t/' ZaaCarry
mutate physical-lambda-body '/^(thm ZaaCarry$/,/^(/s/calls body run/calls run body/' ZaaCarry
mutate physical-lambda-argument '/^(thm ZaaSound$/,/^(/s/origin x t a F b H c w/origin x a t F b H c w/' ZaaSound
mutate physical-lambda-return '/^(thm ZaaSound$/,/^(/s/local H U post/local F G before/' ZaaSound
mutate physical-lambda-closed '/^(thm ZaaSound$/,/^(/s/t F G reads paired space loose/a F G reads paired space loose/' ZaaSound
mutate physical-lambda-family '/^(thm ZaaSound$/,/^(/s/family G U ready before reached post/family G G ready before ready post/' ZaaSound
mutate local-identity-serial '/^(thm ZabNames$/,/^(/s/vars h a r ready seen local/vars h a BiZ ready seen local/' ZabNames
mutate local-identity-handles '/^(thm ZabNames$/,/^(/s/seen other local same/seen other same local/' ZabNames
mutate local-identity-existing '/^(thm ZabFresh$/,/^(/s/unique a t r sa st va vt/unique a t n sa st va vt/' ZabFresh
mutate local-identity-collision '/^(thm ZabFresh$/,/^(/s/clash t prior eq goal/clash a prior eq goal/' ZabFresh
mutate local-identity-issued '/^(thm ZabFresh$/,/^(/s/McBack a v same/McBack t v same/' ZabFresh
mutate local-identity-counter '/^(thm ZabNext$/,/^(/s/bound t (BiS counter) seen local/bound t counter seen local/' ZabNext
mutate local-identity-strict '/^(thm ZabNext$/,/^(/s/BiStrict inj sep counter nat/BiStrict inj sep (BiS counter) nat/' ZabNext
mutate local-identity-before '/^(thm ZabIssue$/,/^(/s/ZabNext inj sep quote S counter/ZabNext inj sep quote T counter/' ZabIssue
mutate local-identity-increment '/^(thm ZabIssue$/,/^(/s/ZabFresh quote S T v (BiS counter)/ZabFresh quote S T v counter/' ZabIssue
mutate local-identity-origin '/^(thm ZabLink$/,/^(/s/old t r seenT nameT/old t r seenT nameA/' ZabLink
mutate local-identity-identity '/^(thm ZabLink$/,/^(/s/unique a t r first second/unique a t BiZ first second/' ZabLink
mutate local-identity-old '/^(thm ZabKeep$/,/^(/s/only k x y F b H c w call/only k x y H b F c w call/' ZabKeep
mutate local-identity-value '/^(thm ZabKeep$/,/^(/s/vars H a r reached seen local/vars F a r reached seen local/' ZabKeep
mutate local-identity-index '/^(thm ZabIndex$/,/^(/s/(word Pk2) v (word BiZ) F b H c w vars/(word Pk2) (word BiZ) v F b H c w vars/' ZabIndex
mutate local-identity-binary '/^(thm ZabAlloc$/,/^(/s/binary (eq (KzLeaf word) leaf)/binary leaf/' ZabAlloc
mutate local-identity-pi '/^(thm ZabProduct$/,/^(/s/(word Pk8) x y F b H c w vars/(word Pk8) y x F b H c w vars/' ZabProduct
mutate local-identity-empty '/^(thm ZabHistory$/,/^(/s/empty r a sa va/empty r t sa va/' ZabHistory
mutate local-identity-monotone '/^(thm ZabHistory$/,/^(/s/BiNext r j (old/BiNext j j (old/' ZabHistory
mutate local-identity-successor '/^(thm ZabHistory$/,/^(/s/quote X Y v j unique nat bound issue/quote X Y v (BiS j) unique nat bound issue/' ZabHistory
mutate local-identity-trace '/^(thm ZabSound$/,/^(/s/quote (view F) (idx (F slot)) trace/quote (view F) (idx (H slot)) trace/' ZabSound
mutate local-identity-transport '/^(thm ZabSound$/,/^(/s/entry (ZabUnique quote) unique/entry (ZabUnique quote) nat/' ZabSound
mutate local-identity-scope '/^(thm ZabSound$/,/^(/s/name entry (local H U post) good/name entry (local H U post) ready/' ZabSound
mutate local-trace-init-base '/^(thm ZacInit$/,/^(/s/(eq (P S) (init S empty))/(init S empty)/' ZacInit
mutate local-trace-stay-heap '/^(thm ZacStay$/,/^(/s/stay S T j (prior/stay T S j (prior/' ZacStay
mutate local-trace-stay-count '/^(thm ZacStay$/,/^(/s/stay S T j (prior/stay S T k (prior/' ZacStay
mutate local-trace-issue-serial '/^(thm ZacIssue$/,/^(/s/fresh S T j v (prior/fresh S T (BiS j) v (prior/' ZacIssue
mutate local-trace-issue-handle '/^(thm ZacIssue$/,/^(/s/fresh S T j v (prior/fresh S T j McZero (prior/' ZacIssue
mutate local-trace-only-key '/^(thm ZacOnly$/,/^(/s/cover k x y F b H c w call/cover k y x F b H c w call/' ZacOnly
mutate local-trace-only-tag '/^(thm ZacOnly$/,/^(/s/left tag field/right tag field/' ZacOnly
mutate local-trace-new-serial '/^(thm ZacNew$/,/^(/s/BiSym (idx first) r serial/BiSym (idx x) r serial/' ZacNew
mutate local-trace-new-field '/^(thm ZacNew$/,/^(/s/right (McWordEq tag k)/left (McWordEq tag k)/' ZacNew
mutate local-trace-new-keep '/^(thm ZacNew$/,/^(/s/keep a prior/keep w prior/' ZacNew
mutate local-trace-old-origin '/^(thm ZacOld$/,/^(/s/cover k x y F b H c w call a seen/cover k x y F b H c w call w seen/' ZacOld
mutate local-trace-old-tag '/^(thm ZacOld$/,/^(/s/vars H a r reached/vars F a r reached/' ZacOld
mutate local-trace-old-exclude '/^(thm ZacOld$/,/^(/s/(fn v MsWord (McWordEq v k))/(fn v MsWord (McWordEq v w))/' ZacOld
mutate local-trace-plain-input '/^(thm ZacPlain$/,/^(/s/addr node k x y F b H c w vars/addr node k x y H b H c w vars/' ZacPlain
mutate local-trace-plain-counter '/^(thm ZacPlain$/,/^(/s/j (idx (H slot)) prior/j (idx (F slot)) prior/' ZacPlain
mutate local-trace-run-counter '/^(thm ZacRun$/,/^(/s/ZzLimit inj sep max j call/ZzLimit inj sep max n call/' ZacRun
mutate local-trace-run-exit '/^(thm ZacRun$/,/^(/s/done result made/done result run/' ZacRun
mutate local-trace-memo-key '/^(thm ZacEditRows$/,/^(/s/McZero tag first second/McZero tag second first/' ZacEditRows
mutate local-trace-memo-domain '/^(thm ZacEditRows$/,/^(/s/mp (McLive S t) (McLive T t)/mpr (McLive S t) (McLive T t)/' ZacEditRows
mutate local-trace-edit-counter '/^(thm ZacEdit$/,/^(/s/pair counter past eq/pair counter past reached/' ZacEdit
mutate local-trace-edit-prefix '/^(thm ZacEdit$/,/^(/s/McKeyKeep S T prefix/McKeyKeep T S prefix/' ZacEdit
mutate local-trace-edit-stable '/^(thm ZacEdit$/,/^(/s/stable F G ready reached/stable G F reached ready/' ZacEdit
mutate local-trace-initial-scan '/^(thm ZacInitial$/,/^(/s/slot L ptr limit sizes scan bare law/slot limit ptr L sizes scan bare law/' ZacInitial
mutate local-trace-initial-blank '/^(thm ZacInitial$/,/^(/s/zero fits blank/zero fits zero/' ZacInitial
mutate local-trace-initial-slot '/^(thm ZacInitial$/,/^(/s/ZacInit quote S (idx (H slot))/ZacInit quote S (idx (H L))/' ZacInitial
mutate local-trace-initial-live '/^(thm ZacInitial$/,/^(/s/only t present syntax row/only McZero present syntax row/' ZacInitial
mutate local-trace-fresh-reload '/^(thm ZacFresh$/,/^(/s/McBack v (word n) read/McBack v (word j) read/' ZacFresh
mutate local-trace-fresh-serial '/^(thm ZacFresh$/,/^(/s/range n (BiUp n max fits)/range j (BiUp n max fits)/' ZacFresh
mutate local-trace-fresh-output '/^(thm ZacFresh$/,/^(/s/(view H) w j (idx (H slot))/(view H) w j (idx (G slot))/' ZacFresh
mutate local-trace-fresh-issue '/^(thm ZacFresh$/,/^(/s/idx addr node k v ty G b H c w/idx addr node k v ty F b H c w/' ZacFresh
mutate local-trace-memo-effect '/^(thm ZacMemo$/,/^(/s/ptr F G ready stable effect/ptr G F ready stable effect/' ZacMemo
mutate local-trace-memo-count '/^(thm ZacMemo$/,/^(/s/(view G) j (idx (G slot))/(view G) j (idx (F slot))/' ZacMemo
mutate local-trace-derive-node '/^(thm ZacDerive$/,/^(/s/node k x y F b G c w vars/node k y x F b G c w vars/' ZacDerive
mutate local-trace-derive-fresh '/^(thm ZacDerive$/,/^(/s/node k ty F b G c w/node k ty F c G b w/' ZacDerive
mutate local-trace-history-boot '/^(thm ZacHistory$/,/^(/s/events known boot memo/events known memo memo/' ZacHistory
mutate local-trace-history-fresh '/^(thm ZacHistory$/,/^(/s/boot memo plain fresh/boot memo plain plain/' ZacHistory
mutate local-trace-extend-tag '/^(thm ZacExtend$/,/^(/s/(q Rw0)/(q Rw1)/' ZacExtend
mutate local-trace-extend-first '/^(thm ZacExtend$/,/^(/s/(q Rw1)/(q Rw2)/' ZacExtend
mutate local-trace-extend-handle '/^(thm ZacExtend$/,/^(/s/(eq (new z V) fresh)/(eq (new a V) fresh)/' ZacExtend
mutate local-trace-extend-old '/^(thm ZacExtend$/,/^(/s/McKeyKeep S V prefix a old/McKeyKeep S V prefix z old/' ZacExtend
mutate local-trace-columns-call '/^(thm ZacColumns$/,/^(/s/L q i x y S D w T E older run/L q i y x S D w T E older run/' ZacColumns
mutate local-trace-columns-heap '/^(thm ZacColumns$/,/^(/s/ZbColumns raw key flag word idx at rows addr view hi H a/ZbColumns raw key flag word idx at rows addr view hi F a/' ZacColumns
mutate local-trace-columns-return '/^(thm ZacColumns$/,/^(/s/row a tag first/row w tag first/' ZacColumns
mutate local-trace-columns-tag '/^(thm ZacColumns$/,/^(/s/McBack tag (raw T p) code/McBack tag (raw T r) code/' ZacColumns
mutate local-trace-columns-first '/^(thm ZacColumns$/,/^(/s/McBack first (raw T r) field/McBack first (raw T r) arg/' ZacColumns
mutate local-trace-guard-call '/^(thm ZacGuard$/,/^(/s/calls i x y F b H c w made/calls i y x F b H c w made/' ZacGuard
mutate local-trace-guard-slot '/^(thm ZacGuard$/,/^(/s/hi L q i x y F D w H E/hi L i q x y F D w H E/' ZacGuard
mutate local-trace-guard-close '/^(thm ZacGuard$/,/^(/s/closure tag x y F b H c w ready/closure tag x y H b F c w ready/' ZacGuard
mutate local-trace-laws-address '/^(thm ZacLaws$/,/^(/s/stable F H ready reached/stable H F reached ready/' ZacLaws
mutate local-trace-laws-stable '/^(thm ZacLaws$/,/^(/s/kept k x y F b H c w ready/kept k x y F c H b w ready/' ZacLaws
mutate local-trace-logical-frame '/^(thm ZacLogical$/,/^(/s/big bound stride frame memo/big bound stride frame quiet/' ZacLogical
mutate local-trace-logical-args '/^(thm ZacLogical$/,/^(/s/project i x y F j G m v call/project i y x F j G m v call/' ZacLogical
mutate local-trace-logical-counter '/^(thm ZacLogical$/,/^(/s/stable cover follow edits initial/stable cover follow edits blank/' ZacLogical
mutate local-trace-transfer-frame '/^(thm ZacTransfer$/,/^(/s/local F G frame/local G F frame/' ZacTransfer
mutate local-trace-transfer-slot '/^(thm ZacTransfer$/,/^(/s/carry S (G slot)/carry S (F slot)/' ZacTransfer
mutate local-trace-physical-node-input '/^(thm ZacPhysicalNodes$/,/^(/s/transfer F G active local before/transfer H G active local before/' ZacPhysicalNodes
mutate local-trace-physical-node-return '/^(thm ZacPhysicalNodes$/,/^(/s/transfer H U active local after/transfer H G active local after/' ZacPhysicalNodes
mutate local-trace-physical-node-args '/^(thm ZacPhysicalNodes$/,/^(/s/sim k x y F b H c w/sim k y x F b H c w/' ZacPhysicalNodes
mutate local-trace-resume-order '/^(thm ZacResume$/,/^(/s/ZxNext stop send/ZxNext send stop/' ZacResume
mutate local-trace-resume-result '/^(thm ZacResume$/,/^(/s/give V c w/give V b w/' ZacResume
mutate local-trace-sim-reload '/^(thm ZacSim$/,/^(/s/(let v (M slot)/(let v (F slot)/' ZacSim
mutate local-trace-sim-prefix '/^(thm ZacSim$/,/^(/s/v active before prefix P/v active before run P/' ZacSim
mutate local-trace-sim-node '/^(thm ZacSim$/,/^(/s/sim k v ty M b H c w/sim k ty v M b H c w/' ZacSim
mutate local-trace-sim-after '/^(thm ZacSim$/,/^(/s/G b U v V c w step made/G b U v V b w step made/' ZacSim
mutate local-trace-physical-memo-entry '/^(thm ZacPhysicalMemo$/,/^(/s/transfer F G active local frame/transfer G F active local frame/' ZacPhysicalMemo
mutate local-trace-physical-memo-return '/^(thm ZacPhysicalMemo$/,/^(/s/transfer X U active local after/transfer X U active local frame/' ZacPhysicalMemo
mutate local-trace-physical-memo-column '/^(thm ZacPhysicalMemo$/,/^(/s/max i Pk5 v b H c w/max i Pk6 v b H c w/' ZacPhysicalMemo
mutate local-trace-physical-memo-guard '/^(thm ZacPhysicalMemo$/,/^(/s/(save allowed)/(save value)/' ZacPhysicalMemo
mutate local-trace-physical-call-after '/^(thm ZacPhysicalCalls$/,/^(/s/transfer H U active local after/transfer H G active local after/' ZacPhysicalCalls
mutate local-trace-physical-call-cost '/^(thm ZacPhysicalCalls$/,/^(/s/fresh k ty G b U c w/fresh k ty G b U b w/' ZacPhysicalCalls
mutate local-trace-physical-order '/^(thm ZacPhysical$/,/^(/s/active local histories nodes plain/active local histories nodes fresh/' ZacPhysical
mutate local-trace-physical-initial '/^(thm ZacPhysical$/,/^(/s/events known initial/events known tags/' ZacPhysical
mutate local-trace-physical-pair '/^(thm ZacPhysical$/,/^(/s/active fixed nodes/active fixed plain/' ZacPhysical
mutate local-trace-reach-init '/^(thm ZacReached$/,/^(/s/slot bare origin) memo/slot bare H) memo/' ZacReached
mutate local-trace-reach-tail '/^(thm ZacReached$/,/^(/s/right syntax tail checked/left syntax tail checked/' ZacReached
mutate local-trace-reach-prefix '/^(thm ZacReached$/,/^(/s/F b M b (M slot) any prefix prior/F b M c (M slot) any prefix prior/' ZacReached
mutate local-trace-reach-reload '/^(thm ZacReached$/,/^(/s/closed k (M slot) ty M/closed k (F slot) ty M/' ZacReached
mutate local-trace-sound-input '/^(thm ZacSound$/,/^(/s/actual origin F back events/actual origin H back events/' ZacSound
mutate local-trace-sound-trace '/^(thm ZacSound$/,/^(/s/vars only distinct leaf trace metadata/vars only distinct leaf prior metadata/' ZacSound
mutate local-trace-sound-typing '/^(thm ZacSound$/,/^(/s/space loose family prior run/space loose family trace run/' ZacSound
mutate binder-trace-exit '/^(thm ZadExit$/,/^(/s/exit (fn X RwAddr n BiI v MsWord (P X))/exit (fn X RwAddr n BiI v MsWord (P F))/' ZadExit
mutate binder-trace-left '/^(thm ZadWalk$/,/^(/s/children x a i close f/children y a i close f/' ZadWalk
mutate binder-trace-thread '/^(thm ZadWalk$/,/^(/s/U r V m v second one/F b V m v second prior/' ZadWalk
mutate binder-trace-leaf '/^(thm ZadWalk$/,/^(/s/(binary (eq (KzLeaf word) leaf))/(binary leaf)/' ZadWalk
mutate binder-trace-rebuilt '/^(thm ZadWalk$/,/^(/s/nodes k u v other/nodes k x y other/' ZadWalk
mutate binder-trace-induct '/^(thm ZadInduct$/,/^(/s/KzInduct keep step advance/KzInduct keep step keep/' ZadInduct
mutate binder-trace-open-arg '/^(thm ZadOpening$/,/^(/s/ZadExit P X r a U n z/ZadExit P X r t U n z/' ZadOpening
mutate binder-trace-open-bound '/^(thm ZadOpening$/,/^(/s/data q)) i/data h)) i/' ZadOpening
mutate binder-trace-open-cases '/^(thm ZadOpening$/,/^(/s/cases prior/cases leaf/' ZadOpening
mutate binder-trace-opened-exit '/^(thm ZadOpened$/,/^(/s/ZadExit P G n z H c w/ZadExit P F n z H c w/' ZadOpened
mutate binder-trace-opened-mode '/^(thm ZadOpened$/,/^(/s/repl y x BiZ BiZ/repl y x BiZ Pk1/' ZadOpened
mutate binder-trace-tail-order '/^(thm ZadTail$/,/^(/s/nodes (word Pk8) x z/nodes (word Pk8) z x/' ZadTail
mutate binder-trace-tail-mode '/^(thm ZadTail$/,/^(/s/repl t a BiZ Pk1/repl t a BiZ BiZ/' ZadTail
mutate binder-trace-tail-heap '/^(thm ZadTail$/,/^(/s/different G n H c w make/different F b H c w make/' ZadTail
mutate binder-trace-origin '/^(thm ZadStart$/,/^(/s/init (P origin)/init (P (CxPut pick origin slot McZero))/' ZadStart
mutate binder-trace-guard '/^(thm ZadPlain$/,/^(/s/bare origin F back prior/bare origin H back prior/' ZadPlain
mutate binder-trace-payload '/^(thm ZadPlain$/,/^(/s/issue k x y F b H/issue k y x F b H/' ZadPlain
mutate binder-trace-fresh-guard '/^(thm ZadFresh$/,/^(/s/bare origin F back prior/bare origin H back prior/' ZadFresh
mutate binder-trace-fresh-cost '/^(thm ZadFresh$/,/^(/s/fresh k ty F b H c w/fresh k ty F c H c w/' ZadFresh
mutate binder-trace-write-args '/^(thm ZadWrite$/,/^(/s/memo t v F b H c w/memo v t F b H c w/' ZadWrite
mutate binder-trace-write-index '/^(thm ZadWrite$/,/^(/s/FsSix (idx t)/FsSix (idx v)/' ZadWrite
mutate binder-trace-close-node '/^(thm ZadClosing$/,/^(/s/nodes (word Pk2) v (word BiZ)/nodes (word Pk2) (word BiZ) v/' ZadClosing
mutate binder-trace-close-local '/^(thm ZadClosing$/,/^(/s/let o (BiS (idx a))/let o (BiS (idx t))/' ZadClosing
mutate binder-trace-close-cost '/^(thm ZadClosing$/,/^(/s/distinct X r U n z call before/distinct X n U n z call before/' ZadClosing
mutate binder-trace-sort-row '/^(thm ZadSortRead$/,/^(/s/give z call bound sort first/give t call bound sort first/' ZadSortRead
mutate binder-trace-sort-depth '/^(thm ZadSortRead$/,/^(/s/head t BiZ F b G n z/head t Pk1 F b G n z/' ZadSortRead
mutate binder-trace-sort-cost '/^(thm ZadSorted$/,/^(/s/keep F b H c u call/keep F b H b u call/' ZadSorted
mutate binder-trace-sort-handle '/^(thm ZadSorted$/,/^(/s/keep F b H c u call/keep F b H c w call/' ZadSorted
mutate binder-trace-saved-args '/^(thm ZadSaved$/,/^(/s/memos t v F b H c w/memos v t F b H c w/' ZadSaved
mutate binder-trace-saved-row '/^(thm ZadSaved$/,/^(/s/ready target live/ready value live/' ZadSaved
mutate binder-trace-value-slot '/^(thm ZadValue$/,/^(/s/max pick t v F b ok save/max pick v t F b ok save/' ZadValue
mutate binder-trace-value-id '/^(thm ZadValue$/,/^(/s/(RwId v)/(RwId w)/' ZadValue
mutate binder-trace-call-depth '/^(thm ZadCall$/,/^(/s/let step (infer t (BiS depth))/let step (infer t depth)/' ZadCall
mutate binder-trace-call-cost '/^(thm ZadCall$/,/^(/s/exit (step F b) got/exit (step F c) got/' ZadCall
mutate binder-trace-gate-branch '/^(thm ZadGateOk$/,/^(/s/CxBypass pi (JzSend step)/CxBypass lam (JzSend step)/' ZadGateOk
mutate binder-trace-gate-heap '/^(thm ZadGateOk$/,/^(/s/exit (step F b) go/exit (step H b) go/' ZadGateOk
mutate binder-trace-seq-local '/^(thm ZadSequence$/,/^(/s/let fresh (ZxFresh word idx max pick slot node (word Pk3) x)/let fresh (ZxFresh word idx max pick slot node (word Pk3) y)/' ZadSequence
mutate binder-trace-seq-source '/^(thm ZadSequence$/,/^(/s/ZadCall inj sep max infer z depth/ZadCall inj sep max infer y depth/' ZadSequence
mutate binder-trace-seq-budget '/^(thm ZadSequence$/,/^(/s/z depth N n F b t second/z depth N m F b t second/' ZadSequence
mutate binder-trace-seq-save '/^(thm ZadSequence$/,/^(/s/closed saved/saved closed/' ZadSequence
mutate binder-trace-physical-type '/^(thm ZadPhysical$/,/^(/s/writes G t v entry source fit/writes G t t entry source fit/' ZadPhysical
mutate binder-trace-physical-index '/^(thm ZadPhysical$/,/^(/s/ZvSlot live A n F G pick (A j) v/ZvSlot live A n F G pick (A j) t/' ZadPhysical
mutate binder-trace-physical-local '/^(thm ZadPhysical$/,/^(/s/(local H U post/(local F G frame/' ZadPhysical
mutate binder-trace-writes-rule '/^(thm ZadWrites$/,/^(/s/left (SzRoom/right (SzRoom/' ZadWrites
mutate binder-trace-writes-node '/^(thm ZadWrites$/,/^(/s/slot bare origin ptr lo count/slot actual origin ptr lo count/' ZadWrites
mutate binder-trace-writes-pair '/^(thm ZadWrites$/,/^(/s/heads local fixed paired writes/heads local fixed writes paired/' ZadWrites
mutate binder-trace-result-path '/^(thm ZadResult$/,/^(/s/MmAfter D KNil d S T reach path/MmAfter D KNil d T S reach path/' ZadResult
mutate binder-trace-result-stable '/^(thm ZadResult$/,/^(/s/MmAdvance D KNil d S T v/MmAdvance D KNil d S T w/' ZadResult
mutate binder-trace-stored-tag '/^(thm ZadStored$/,/^(/s/MmStore D KNil d S T McI t v/MmStore D KNil d S T McW t v/' ZadStored
mutate binder-trace-stored-args '/^(thm ZadStored$/,/^(/s/dec edit src live/dec edit live src/' ZadStored
mutate binder-trace-returned-bound '/^(thm ZadReturned$/,/^(/s/writes H t v input live bound goal/writes H t v input live fits goal/' ZadReturned
mutate binder-trace-returned-heap '/^(thm ZadReturned$/,/^(/s/ZadStored M D d view x u v v F H U t/ZadStored M D d view x u v v F H G t/' ZadReturned
mutate binder-trace-returned-src '/^(thm ZadReturned$/,/^(/s/give ready src syntax reach/give ready live syntax reach/' ZadReturned
mutate binder-trace-trace-head '/^(thm ZadTrace$/,/^(/s/(reduce ty) A j B l level/(reduce x) A j B l level/' ZadTrace
mutate binder-trace-trace-fresh '/^(thm ZadTrace$/,/^(/s/new (word Pk3) x B l C m a/new (word Pk3) x A l C m a/' ZadTrace
mutate binder-trace-trace-open '/^(thm ZadTrace$/,/^(/s/y a open C m N n z/y x open C m N n z/' ZadTrace
mutate binder-trace-trace-body '/^(thm ZadTrace$/,/^(/s/recurse z N n F b t body prepared/recurse z N n F b t body local/' ZadTrace
mutate binder-trace-trace-close '/^(thm ZadTrace$/,/^(/s/H c v close before/H c v close prepared/' ZadTrace
mutate binder-trace-trace-write '/^(thm ZadTrace$/,/^(/s/src dst save after/src dst save before/' ZadTrace
mutate binder-trace-link-order '/^(thm ZadLink$/,/^(/s/alloc ready body arg natural/alloc ready arg body natural/' ZadLink
mutate binder-trace-link-pi '/^(thm ZadLink$/,/^(/s/product H x z n G/product H z x n G/' ZadLink
mutate binder-trace-link-path '/^(thm ZadLink$/,/^(/s/NzPath D d S U V before after/NzPath D d S V U before after/' ZadLink
mutate binder-trace-row-domain '/^(thm ZadRow$/,/^(/s/(lam x y) first second/(lam y x) first second/' ZadRow
mutate binder-trace-row-path '/^(thm ZadRow$/,/^(/s/NzPath D d S F H prefix path/NzPath D d S F H path prefix/' ZadRow
mutate binder-trace-row-keep '/^(thm ZadRow$/,/^(/s/McKeyKeep S H keep root live/McKeyKeep S H keep x first/' ZadRow
mutate binder-trace-carry-store '/^(thm ZadCarry$/,/^(/s/x t a F G b H U c w rank/x t a F G b U H c w rank/' ZadCarry
mutate binder-trace-carry-entry '/^(thm ZadCarry$/,/^(/s/product ready domain inferred arg/product ready domain arg inferred/' ZadCarry
mutate binder-trace-carry-back '/^(thm ZadCarry$/,/^(/s/progress (view G) T/progress (view F) T/' ZadCarry
mutate binder-trace-end-events '/^(thm ZadEnd$/,/^(/s/actual origin F back events/actual origin H back events/' ZadEnd
mutate binder-trace-end-serial '/^(thm ZadEnd$/,/^(/s/input nat name entry (local H U post) good/input nat name entry (local F G before) good/' ZadEnd
mutate binder-trace-end-tail '/^(thm ZadEnd$/,/^(/s/ready before reached post) logical/ready before reached post) run/' ZadEnd
mutate binder-trace-finish-origin '/^(thm ZadFinish$/,/^(/s/ZadRow D d key word root x y/ZadRow D d key word root y x/' ZadFinish
mutate binder-trace-finish-term '/^(thm ZadFinish$/,/^(/s/start post/end post/' ZadFinish
mutate binder-trace-finish-ready '/^(thm ZadFinish$/,/^(/s/prior ready src/prior ready result/' ZadFinish
mutate binder-trace-second-base '/^(thm ZadSecond$/,/^(/s/at n BiZ i cols q0/at n BiZ j cols q0/' ZadSecond
mutate binder-trace-second-stride '/^(thm ZadSecond$/,/^(/s/at IaEight n Pk2 N BiZ/at IaEight n Pk1 N BiZ/' ZadSecond
mutate binder-trace-fields-pair '/^(thm ZadFields$/,/^(/s/reads S G couple goal/reads G S couple goal/' ZadFields
mutate binder-trace-fields-offset '/^(thm ZadFields$/,/^(/s/copy i b0/copy j b1/' ZadFields
mutate binder-trace-fields-order '/^(thm ZadFields$/,/^(/s/codeG first second/codeG second first/' ZadFields
mutate binder-trace-sound-entry '/^(thm ZadSound$/,/^(/s/actual origin S back start/actual origin E back start/' ZadSound
mutate binder-trace-sound-root '/^(thm ZadSound$/,/^(/s/frame layout different prior seen tag/frame layout different prior seen start/' ZadSound
mutate binder-trace-sound-body '/^(thm ZadSound$/,/^(/s/domain kind fresh opened body goal/domain kind fresh opened domain goal/' ZadSound
mutate binder-trace-sound-serial '/^(thm ZadSound$/,/^(/s/BiNext BiZ (idx (B slot)) (natural (B slot))/BiNext BiZ (idx (S slot)) (natural (S slot))/' ZadSound
mutate binder-trace-sound-family '/^(thm ZadSound$/,/^(/s/family H c v close/family F c v close/' ZadSound
mutate binder-trace-sound-store '/^(thm ZadSound$/,/^(/s/checked ready finish writes save/checked ready finish writes close/' ZadSound
mutate binder-body-quote '/^(thm ZaeAcross$/,/^(/s/(quote X u (restrict X good))/(quote X u good)/' ZaeAcross
mutate binder-body-tags '/^(thm ZaeAcross$/,/^(/s/tags fits val smaller/tags fits val quote/' ZaeAcross
mutate binder-body-tail-read '/^(thm ZaeAcross$/,/^(/s/(read H z (restrict H sh) sz)/(read H z sh sz)/' ZaeAcross
mutate binder-body-first-read '/^(thm ZaeAcross$/,/^(/s/(quote J w sj sw)/(quote B y ready seen)/' ZaeAcross
mutate binder-body-subst '/^(thm ZaeOpen$/,/^(/s/valid y a BiZ BiZ HmHeadLimit/valid a y BiZ BiZ HmHeadLimit/' ZaeOpen
mutate binder-body-seen '/^(thm ZaeOpen$/,/^(/s/call ready sy sa/call ready sa sy/' ZaeOpen
mutate binder-body-exit '/^(thm ZaeOpen$/,/^(/s/W m H b v call/W m J n z call/' ZaeOpen
mutate binder-body-limit '/^(thm ZaeOpen$/,/^(/s/(natural loose) limit/(natural y) limit/' ZaeOpen
mutate binder-body-counter '/^(thm ZaeClose$/,/^(/s/(view F) counter trace/(view F) serial trace/' ZaeClose
mutate binder-body-local '/^(thm ZaeClose$/,/^(/s/(ZabSeen S a)) sa/(ZabSeen S t)) st/' ZaeClose
mutate binder-body-index '/^(thm ZaeClose$/,/^(/s/vars only distinct build/vars only leaf build/' ZaeClose
mutate binder-body-replace '/^(thm ZaeClose$/,/^(/s/rows forks t a BiZ/rows forks a t BiZ/' ZaeClose
mutate binder-body-prepare '/^(thm ZaeBefore$/,/^(/s/y a open C m N n z/a y open C m N n z/' ZaeBefore
mutate binder-body-call '/^(thm ZaeBefore$/,/^(/s/recurse z N n F b t/recurse t N n F b z/' ZaeBefore
mutate binder-body-issue '/^(thm ZaeBefore$/,/^(/s/a fresh check/a fresh first/' ZaeBefore
mutate binder-body-move '/^(thm ZaeStable$/,/^(/s/local H U exit/local F G entry/' ZaeStable
mutate binder-body-prefix '/^(thm ZaeStable$/,/^(/s/stable G U first second/stable U G second first/' ZaeStable
mutate binder-body-move-f '/^(thm ZaeFamily$/,/^(/s/moveF (fn T/moveN (fn T/' ZaeFamily
mutate binder-body-family '/^(thm ZaeFamily$/,/^(/s/(e S z) (e (view F) t)/(e S t) (e (view F) z)/' ZaeFamily
mutate binder-body-move-c '/^(thm ZaePath$/,/^(/s/moveC P initial/moveN P initial/' ZaePath
mutate binder-body-move-n '/^(thm ZaePath$/,/^(/s/(P T) (P (view N))/(P T) (P (view C))/' ZaePath
mutate binder-body-serial '/^(thm ZaeFresh$/,/^(/s/serial (BiS (idx (h slot)))/serial (BiS (idx (B slot)))/' ZaeFresh
mutate binder-body-view '/^(thm ZaeFresh$/,/^(/s/local B h start/local h B start/' ZaeFresh
mutate binder-body-sim '/^(thm ZaeFresh$/,/^(/s/sim B l C m a run/sim B l C m x run/' ZaeFresh
mutate binder-body-type '/^(thm ZaeFresh$/,/^(/s/issue x h l G m a ready/issue a h l G m a ready/' ZaeFresh
mutate binder-body-both '/^(thm ZaeCase$/,/^(/s/(fork k s x y (pair (M x) (M y) first second))/(fork k s x y (pair (M x) (M y) second first))/' ZaeCase
mutate binder-body-left '/^(thm ZaeFork$/,/^(/s/(mx u sx (BiId X))/(mx v sy (BiId X))/' ZaeFork
mutate binder-body-right '/^(thm ZaeFork$/,/^(/s/(my v sy (BiId Y))/(my u sx (BiId Y))/' ZaeFork
mutate binder-body-fork '/^(thm ZaeFork$/,/^(/s/ZeDecision split word idx tag (word Pk10)/ZeDecision split word idx tag (word Pk9)/' ZaeFork
mutate binder-body-child '/^(thm ZaeBound$/,/^(/s/(bound r i old eq)/(bound t i seen eq)/' ZaeBound
mutate binder-body-order '/^(thm ZaeBound$/,/^(/s/k s x y first second))/k s x y second first))/' ZaeBound
mutate binder-body-sort-head '/^(thm ZaeSort$/,/^(/s/reduce u call/reduce ty call/' ZaeSort
mutate binder-body-sort-tag '/^(thm ZaeSort$/,/^(/s/copy i bound/copy p first/' ZaeSort
mutate binder-body-sort-level '/^(thm ZaeSort$/,/^(/s/copy p first/copy i bound/' ZaeSort
mutate binder-body-sort-live '/^(thm ZaeSort$/,/^(/s/(McLive T u)) liveU/(McLive T u)) liveTy/' ZaeSort
mutate binder-body-sort-path '/^(thm ZaeSort$/,/^(/s/(view B) sa ab/(view B) ab sa/' ZaeSort
mutate binder-body-sort-infer '/^(thm ZaeSort$/,/^(/s/(view A) x ty reach domain/(view A) ty x reach domain/' ZaeSort
mutate binder-body-sort-reduce '/^(thm ZaeSort$/,/^(/s/(view B) ty u reachA step/(view B) u ty reachA step/' ZaeSort
mutate binder-body-input '/^(thm ZaeInput$/,/^(/s/S x F unit reach sx/S a F unit reach sx/' ZaeInput
mutate binder-body-under '/^(thm ZaeInput$/,/^(/s/(MzCalls D A)/(MzCalls D B)/' ZaeInput
mutate binder-body-sort '/^(thm ZaeInput$/,/^(/s/(sort T i)) sorted/(sort B i)) sorted/' ZaeInput
mutate binder-body-old '/^(thm ZaeOlder$/,/^(/s/(view B) old traceB goal/(view B) (BiS old) traceB goal/' ZaeOlder
mutate binder-body-old-move '/^(thm ZaeOlder$/,/^(/s/local B G frame/local G B frame/' ZaeOlder
mutate binder-body-old-layout '/^(thm ZaeOlder$/,/^(/s/addr code G old back layout ready/addr code B old back layout ready/' ZaeOlder
mutate binder-body-old-trace '/^(thm ZaeOlder$/,/^(/s/(ZabBound quote S old)) bound/(ZabBound quote S old)) unique/' ZaeOlder
mutate binder-body-old-seen '/^(thm ZaeOlder$/,/^(/s/(ZabSeen S y)) syB/(ZabSeen S McZero)) syB/' ZaeOlder
mutate binder-body-old-return '/^(thm ZaeOlder$/,/^(/s/(older S) goal/goal (older S)/' ZaeOlder
mutate binder-body-local-domain '/^(thm ZaeIssue$/,/^(/s/buckets ty h b G n a/buckets a h b G n ty/' ZaeIssue
mutate binder-body-local-budget '/^(thm ZaeIssue$/,/^(/s/buckets ty h b G n a/buckets ty h n G b a/' ZaeIssue
mutate binder-body-local-slot '/^(thm ZaeIssue$/,/^(/s/tree target slot limit buckets ty/tree target limit slot buckets ty/' ZaeIssue
mutate binder-body-local-trace '/^(thm ZaeIssue$/,/^(/s/zero shape syntax leaf stable range trace/zero shape syntax leaf stable range range/' ZaeIssue
mutate binder-body-link '/^(thm ZaeLink$/,/^(/s/moveC moveN path/moveN moveC path/' ZaeLink
mutate binder-body-opened '/^(thm ZaeLink$/,/^(/s/C W N J moveC/C J N W moveC/' ZaeLink
mutate binder-body-kids-tag '/^(thm ZaeKids$/,/^(/s/layout ready parent different codeG/layout ready parent different tag/' ZaeKids
mutate binder-body-kids-body '/^(thm ZaeKids$/,/^(/s/second (ZabSeen T) body/second (ZabSeen T) domain/' ZaeKids
mutate binder-body-sound-counter '/^(thm ZaeSound$/,/^(/s/row (natural (B slot)) localsW/row (natural (F slot)) localsW/' ZaeSound
mutate binder-body-sound-domain '/^(thm ZaeSound$/,/^(/s/reach sx pathSF st sa closed sorted/reach sy pathSF st sa closed sorted/' ZaeSound
mutate binder-body-sound-scope '/^(thm ZaeSound$/,/^(/s/moveN moveF family/moveN moveC family/' ZaeSound
mutate binder-body-sound-body '/^(thm ZaeSound$/,/^(/s/nat nameW out typed result/nat nameW out family result/' ZaeSound
mutate binder-body-sound-close '/^(thm ZaeSound$/,/^(/s/traceF moveF readyG st sa nat name close/traceB moveF readyG st sa nat name close/' ZaeSound
mutate binder-body-sound-quote '/^(thm ZaeSound$/,/^(/s/sameSC holds)/sameSC holds) unit/' ZaeSound
mutate binder-scope-here-pair '/^(thm ZafHere$/,/^(/s/VTwoL th v (g serial)/VTwoR th v (g serial)/' ZafHere
mutate binder-scope-here-value '/^(thm ZafHere$/,/^(/s/(BiRefl serial) (VRefl v)/(BiRefl serial) (VRefl (g serial))/' ZafHere
mutate binder-scope-here-hit '/^(thm ZafHere$/,/^(/s/(right hit (VEq z v))/(left hit (VEq z v))/' ZafHere
mutate binder-scope-apart-pair '/^(thm ZafApart$/,/^(/s/VTwoR th v (g i)/VTwoL th v (g i)/' ZafApart
mutate binder-scope-apart-index '/^(thm ZafApart$/,/^(/s/diff (VRefl (g i))/diff (VRefl (g serial))/' ZafApart
mutate binder-scope-apart-case '/^(thm ZafApart$/,/^(/s/(diff (left hit (VEq z v) new)/(diff (right hit (VEq z v) new)/' ZafApart
mutate binder-scope-requote-env '/^(thm ZafRequote$/,/^(/s/give (BqConst (j i))/give (BqConst (g i))/' ZafRequote
mutate binder-scope-requote-app '/^(thm ZafRequote$/,/^(/s/BqApply sep p k a c/BqApply sep p k c a/' ZafRequote
mutate binder-scope-requote-shift '/^(thm ZafRequote$/,/^(/s/qa qc BsEnter/qa qc BsStay/' ZafRequote
mutate binder-scope-unique-index '/^(thm ZafUnique$/,/^(/s/MzBound inj sep keys p atoms g g i/MzBound inj sep keys p atoms g g BiZ/' ZafUnique
mutate binder-scope-unique-fork '/^(thm ZafUnique$/,/^(/s/k b l r lhs rhs/k b l r rhs lhs/' ZafUnique
mutate binder-scope-unique-right '/^(thm ZafUnique$/,/^(/s/x y qx qy/x y qx qx/' ZafUnique
mutate binder-scope-carry-body '/^(thm ZafCarry$/,/^(/s/(body Y j z walk make)/(body Y j t walk make)/' ZafCarry
mutate binder-scope-carry-arg '/^(thm ZafCarry$/,/^(/s/ready inferred arg nat local run/ready arg inferred nat local run/' ZafCarry
mutate binder-scope-carry-live '/^(thm ZafCarry$/,/^(/s/(live U w) path output/(live U w) path inferred/' ZafCarry
mutate binder-scope-carry-domain '/^(thm ZafCarry$/,/^(/s/pi product reach domain close make/pi product reach inferred close make/' ZafCarry
mutate binder-scope-domain-sum '/^(thm ZafDomain$/,/^(/s/FgSumThree inj sep (idx x) c sum/FgSumThree inj sep (idx ty) c sum/' ZafDomain
mutate binder-scope-domain-zero '/^(thm ZafDomain$/,/^(/s/(McBack (word BiZ) McZero empty)/empty/' ZafDomain
mutate binder-scope-domain-frame '/^(thm ZafDomain$/,/^(/s/local S G frame/local G S frame/' ZafDomain
mutate binder-scope-domain-read '/^(thm ZafDomain$/,/^(/s/names f atoms g G x/names f atoms g S x/' ZafDomain
mutate binder-scope-domain-bound '/^(thm ZafDomain$/,/^(/s/len x S G reads pairSG space loose/len x S G reads pairSG bound loose/' ZafDomain
mutate binder-scope-local-name '/^(thm ZafLocal$/,/^(/s/serial v X u name/serial v T u name/' ZafLocal
mutate binder-scope-local-update '/^(thm ZafLocal$/,/^(/s/ZafHere th g serial v/ZafHere th g serial (g serial)/' ZafLocal
mutate binder-scope-local-term '/^(thm ZafLocal$/,/^(/s/z A qz domain/z A qu domain/' ZafLocal
mutate binder-scope-old-term '/^(thm ZafOld$/,/^(/s/rowX boundX u x/rowX boundT u x/' ZafOld
mutate binder-scope-old-type '/^(thm ZafOld$/,/^(/s/rowT boundT z ty/rowT boundX z ty/' ZafOld
mutate binder-scope-old-infer '/^(thm ZafOld$/,/^(/s/McReverse u x left/McReverse x u left/' ZafOld
mutate binder-scope-exit-save '/^(thm ZafExit$/,/^(/s/pick root t H b F c w save/pick t root H b F c w save/' ZafExit
mutate binder-scope-exit-stable '/^(thm ZafExit$/,/^(/s/stable H F prior after prefix t st/stable H F prior after prefix root st/' ZafExit
mutate binder-scope-exit-frame '/^(thm ZafExit$/,/^(/s/local H G frame/local G H frame/' ZafExit
mutate binder-scope-exit-bound '/^(thm ZafExit$/,/^(/s/pairHG fits loose/pairHG room loose/' ZafExit
mutate binder-scope-exit-zero '/^(thm ZafExit$/,/^(/s/(G (addr G j)) zero clear/(G (addr G q)) zero clear/' ZafExit
mutate binder-scope-end-family '/^(thm ZafEnd$/,/^(/s/(family G U ready before reached post)/(family U G reached post ready before)/' ZafEnd
mutate binder-scope-end-return '/^(thm ZafEnd$/,/^(/s/(local H U post)/(local F G before)/' ZafEnd
mutate binder-scope-end-product '/^(thm ZafEnd$/,/^(/s/vars only leaf product/vars only leaf alloc/' ZafEnd
mutate binder-scope-end-input '/^(thm ZafEnd$/,/^(/s/input nat name entry/input nat name local/' ZafEnd
mutate binder-scope-end-counter '/^(thm ZafEnd$/,/^(/s/(idx (F slot)) trace/(idx (H slot)) trace/' ZafEnd
mutate binder-scope-let-value '/^(thm ZafLet$/,/^(/s/value v x ty qx qty/value v x ty qx qy/' ZafLet
mutate binder-scope-let-open '/^(thm ZafLet$/,/^(/s/rowX opened qy qx qu/rowX opened qx qy qu/' ZafLet
mutate binder-scope-let-body '/^(thm ZafLet$/,/^(/s/body v u result qu output/body v x result qu output/' ZafLet
mutate binder-scope-let-rule '/^(thm ZafLet$/,/^(/s/bind KNil x y result run/bind KNil y x result run/' ZafLet
mutate binder-scope-app-fun '/^(thm ZafApp$/,/^(/s/(function v x ft qx qf/(function v y ft qy qf/' ZafApp
mutate binder-scope-app-arg '/^(thm ZafApp$/,/^(/s/(argument v y arg qy qr/(argument v x arg qx qr/' ZafApp
mutate binder-scope-app-head '/^(thm ZafApp$/,/^(/s/(head v ft a u qf qa qu/(head v ft u a qf qu qa/' ZafApp
mutate binder-scope-app-check '/^(thm ZafApp$/,/^(/s/(compare v a arg qa qr/(compare v arg a qr qa/' ZafApp
mutate binder-scope-app-open '/^(thm ZafApp$/,/^(/s/closed opened qu qy result/closed opened qu qx result/' ZafApp
mutate binder-scope-commit-src '/^(thm ZafCommit$/,/^(/s/src dst (opened H typed)/src dst (opened E typed)/' ZafCommit
mutate binder-scope-commit-path '/^(thm ZafCommit$/,/^(/s/NzPath D d S H E path tail/NzPath D d S H E tail path/' ZafCommit
mutate binder-scope-commit-end '/^(thm ZafCommit$/,/^(/s/opened E after/opened H after/' ZafCommit
mutate binder-scope-finish-write '/^(thm ZafFinish$/,/^(/s/prefix checked ready finish writes save/prefix checked ready finish writes finish/' ZafFinish
mutate binder-scope-finish-check '/^(thm ZafFinish$/,/^(/s/writes H root v input dst bound goal/writes H root v input dst fits goal/' ZafFinish
mutate binder-scope-finish-path '/^(thm ZafFinish$/,/^(/s/NzPath D d A B T prefix through/NzPath D d A B T through prefix/' ZafFinish
mutate binder-scope-finish-value '/^(thm ZafFinish$/,/^(/s/ZafCommit D d A T (view next) root v live/ZafCommit D d A T (view next) root w live/' ZafFinish
mutate binder-scope-edit-field '/^(thm ZafEdit$/,/^(/s/prefix types x y ptr both old/prefix heads x y ptr both old/' ZafEdit
mutate binder-scope-edit-source '/^(thm ZafEdit$/,/^(/s/cache x y saved/cache y x saved/' ZafEdit
mutate binder-scope-edit-move '/^(thm ZafEdit$/,/^(/s/(move y dst)/(move x src)/' ZafEdit
mutate binder-scope-edit-result '/^(thm ZafEdit$/,/^(/s/result (test (tree E x))/result (test (tree H x))/' ZafEdit
mutate binder-scope-store-key '/^(thm ZafStore$/,/^(/s/(McOne McI root t) stable/(McOne McI t root) stable/' ZafStore
mutate binder-scope-store-stable '/^(thm ZafStore$/,/^(/s/stable prior after edit/stable after prior edit/' ZafStore
mutate binder-scope-store-seen '/^(thm ZafStore$/,/^(/s/root t) seen good/root t) good seen/' ZafStore
mutate binder-scope-read-column '/^(thm ZafRead$/,/^(/s/let i (FsSix (idx root))/let i (FxFive (idx root))/' ZafRead
mutate binder-scope-read-row '/^(thm ZafRead$/,/^(/s/stride range lt reads/stride range lt fields/' ZafRead
mutate binder-scope-read-type '/^(thm ZafRead$/,/^(/s/v ty saved/v head saved/' ZafRead
mutate binder-scope-read-present '/^(thm ZafRead$/,/^(/s/ty saved) present/ty saved) zero/' ZafRead
mutate binder-scope-scope-save '/^(thm ZafScope$/,/^(/s/SzTail inj sep idx addr len max pick root t/SzTail inj sep idx addr len max pick t root/' ZafScope
mutate binder-scope-scope-seen '/^(thm ZafScope$/,/^(/s/ZabSeen S t/ZabSeen S w/' ZafScope
mutate binder-scope-scope-fit '/^(thm ZafScope$/,/^(/s/reads pairHG fits loose/reads pairHG room loose/' ZafScope
mutate binder-scope-scope-free '/^(thm ZafScope$/,/^(/s/let k (idx (G (addr G (BiS j))))/let k (idx (G (addr G j)))/' ZafScope
mutate binder-scope-scope-src '/^(thm ZafScope$/,/^(/s/free G t ready seen/free G root ready seen/' ZafScope
mutate binder-scope-lift-key '/^(thm ZafLift$/,/^(/s/(cache x t ptr P/(cache t x ptr P/' ZafLift
mutate binder-scope-lift-src '/^(thm ZafLift$/,/^(/s/(rows x src P/(rows x dst P/' ZafLift
mutate binder-scope-lift-dst '/^(thm ZafLift$/,/^(/s/(rows t dst P/(rows x src P/' ZafLift
mutate binder-scope-lift-order '/^(thm ZafLift$/,/^(/s/nat term before result older/nat term older result before/' ZafLift
mutate binder-scope-lift-infer '/^(thm ZafLift$/,/^(/s/older qu qz infer/older qz qu infer/' ZafLift
mutate binder-scope-before-key '/^(thm ZafBefore$/,/^(/s/ZaLocal keys i/ZaLocal keys serial/' ZafBefore
mutate binder-scope-before-max '/^(thm ZafBefore$/,/^(/s/BiLeftMax u v f free/BiRightMax u v f free/' ZafBefore
mutate binder-scope-before-path '/^(thm ZafBefore$/,/^(/s/second i path/first i path/' ZafBefore
mutate binder-scope-before-occurs '/^(thm ZafBefore$/,/^(/s/same (ZzOccurs serial)/same (ZzOccurs b)/' ZafBefore
mutate binder-scope-before-loose '/^(thm ZafBefore$/,/^(/s/BiUp serial b/BiUp serial l/' ZafBefore
mutate binder-scope-cold-root '/^(thm ZafCold$/,/^(/s/bound x t ptr/bound t x ptr/' ZafCold
mutate binder-scope-cold-scope '/^(thm ZafCold$/,/^(/s/l b nat row older name/l b nat row older row/' ZafCold
mutate binder-scope-cold-serial '/^(thm ZafCold$/,/^(/s/keys serial X l b nat/keys b X l b nat/' ZafCold
mutate binder-scope-expose-guard '/^(thm ZafExpose$/,/^(/s/under name/under seen/' ZafExpose
mutate binder-scope-expose-hit '/^(thm ZafExpose$/,/^(/s/right cache hit both P/left cache hit both P/' ZafExpose
mutate binder-scope-write-exit '/^(thm ZafWrite$/,/^(/s/edit X)) (writes room)/edit X)) (writes fits)/' ZafWrite
mutate binder-scope-write-scope '/^(thm ZafWrite$/,/^(/s/reads free st save/reads free seen save/' ZafWrite
mutate binder-scope-write-key '/^(thm ZafWrite$/,/^(/s/H E root t stable prior/H E t root stable prior/' ZafWrite
mutate binder-scope-write-entry '/^(thm ZafWrite$/,/^(/s/st closed (typed closed)/st closed (typed st)/' ZafWrite
mutate binder-scope-leaf-memo '/^(thm ZafLeafRun$/,/^(/s/depthNat present run goal/depthNat empty run goal/' ZafLeafRun
mutate binder-scope-leaf-field '/^(thm ZafLeafRun$/,/^(/s/k (XzFun idx addr H root) t H m/k t (XzFun idx addr H root) H m/' ZafLeafRun
mutate binder-scope-leaf-write '/^(thm ZafLeafRun$/,/^(/s/prior after seen st cache writes/prior after st seen cache writes/' ZafLeafRun
mutate binder-scope-leaf-name '/^(thm ZafLeafRun$/,/^(/s/r nat selected row/r nat row selected/' ZafLeafRun
mutate binder-scope-leaf-cache '/^(thm ZafLeafRun$/,/^(/s/reads cache seen present/reads cache st present/' ZafLeafRun
mutate binder-scope-leaf-source '/^(thm ZafLeafRun$/,/^(/s/test root w name/test w root name/' ZafLeafRun
mutate binder-scope-lookup-side '/^(thm ZafLookup$/,/^(/s/local H G same/local G H same/' ZafLookup
mutate binder-scope-lookup-address '/^(thm ZafLookup$/,/^(/s/aligned i fits nz present/aligned (idx root) fits nz present/' ZafLookup
mutate binder-scope-lookup-field '/^(thm ZafLookup$/,/^(/s/cache root v/cache v root/' ZafLookup
mutate binder-scope-lookup-cast '/^(thm ZafLookup$/,/^(/s/McBack v u (aligned i fits)/McBack u v (aligned i fits)/' ZafLookup
mutate binder-scope-miss-call '/^(thm ZafMiss$/,/^(/s/ok nat empty run P/ok nat empty empty P/' ZafMiss
mutate binder-scope-miss-exit '/^(thm ZafMiss$/,/^(/s/exit (step S mid) branch/exit (step S budget) branch/' ZafMiss
mutate binder-scope-miss-cost '/^(thm ZafMiss$/,/^(/s/give mid cost/give budget cost/' ZafMiss
mutate binder-scope-return-miss '/^(thm ZafReturn$/,/^(/s/miss mid absent cost branch/miss n absent cost branch/' ZafReturn
mutate binder-scope-return-loose '/^(thm ZafReturn$/,/^(/s/stable prior after st path save/stable after prior st path save/' ZafReturn
mutate binder-scope-return-path '/^(thm ZafReturn$/,/^(/s/(view F) before path/(view F) path before/' ZafReturn
mutate binder-scope-return-hit '/^(thm ZafReturn$/,/^(/s/hit present (result N memo)/hit present (result F memo)/' ZafReturn
mutate binder-scope-across-fresh '/^(thm ZafAcross$/,/^(/s/keep nat row fresh r u qr source/keep nat row fresh u r qr source/' ZafAcross
mutate binder-scope-across-open '/^(thm ZafAcross$/,/^(/s/value opened original qx/value opened qr qx/' ZafAcross
mutate binder-scope-across-local '/^(thm ZafAcross$/,/^(/s/typed v x ty qx qty/typed v ty x qty qx/' ZafAcross
mutate binder-scope-across-close '/^(thm ZafAcross$/,/^(/s/take p f atoms j g serial/take p f atoms g j serial/' ZafAcross
mutate binder-scope-child-hit '/^(thm ZafChild$/,/^(/s/hit (miss F c w) run/hit (miss N c w) run/' ZafChild
mutate binder-scope-child-charge '/^(thm ZafChild$/,/^(/s/F c w zero empty back/F c w zero back empty/' ZafChild
mutate binder-scope-child-case '/^(thm ZafChild$/,/^(/s/stable nat after/stable nat nat/' ZafChild
mutate binder-scope-views-input '/^(thm ZafViews$/,/^(/s/tree W J before) sz/tree W J before) sy/' ZafViews
mutate binder-scope-views-type '/^(thm ZafViews$/,/^(/s/read G t good seen/read F t good seen/' ZafViews
mutate binder-scope-views-closed '/^(thm ZafViews$/,/^(/s/read Y w end sw/read Y w end sz/' ZafViews
mutate binder-scope-views-link '/^(thm ZafViews$/,/^(/s/tags row small fresh nat name start/tags row small fresh nat name stop/' ZafViews
mutate binder-scope-sound-lambda '/^(thm ZafSound$/,/^(/s/reach seen first second rootRow/reach seen second first rootRow/' ZafSound
mutate binder-scope-sound-body '/^(thm ZafSound$/,/^(/s/fresh opened body close save P/fresh opened close body save P/' ZafSound
mutate binder-scope-sound-view '/^(thm ZafSound$/,/^(/s/out moveN moveF readyG/out moveF moveN readyG/' ZafSound
mutate binder-scope-sound-end '/^(thm ZafSound$/,/^(/s/name each unique traceF loF close/name each unique traceF loF body/' ZafSound
mutate binder-scope-sound-save '/^(thm ZafSound$/,/^(/s/checked ok finish writes save/checked ok finish writes close/' ZafSound
mutate local-repeat-keep-bound '/^(thm ZagKeep$/,/^(/s/nat row older name/nat row older row/' ZagKeep
mutate local-repeat-keep-root '/^(thm ZagKeep$/,/^(/s/keys serial X l b/keys serial T l b/' ZagKeep
mutate local-repeat-keep-write '/^(thm ZagKeep$/,/^(/s/stable prior after seen good/stable prior after target good/' ZagKeep
mutate local-repeat-keep-state '/^(thm ZagKeep$/,/^(/s/H E root t/E H root t/' ZagKeep
mutate local-repeat-empty-bound '/^(thm ZagEmpty$/,/^(/s/bound root v ptr/bound v root ptr/' ZagEmpty
mutate local-repeat-empty-key '/^(thm ZagEmpty$/,/^(/s/keys serial X l b nat/keys b X l b nat/' ZagEmpty
mutate local-repeat-empty-frame '/^(thm ZagEmpty$/,/^(/s/local H G same/local G H same/' ZagEmpty
mutate local-repeat-empty-type '/^(thm ZagEmpty$/,/^(/s/eq (McPointer McTypeAt (view G) root)/eq (McPointer McHeadAt (view G) root)/' ZagEmpty
mutate local-repeat-empty-copy '/^(thm ZagEmpty$/,/^(/s/aligned i fits nz present/aligned (idx root) fits nz present/' ZagEmpty
mutate local-repeat-repeat-field '/^(thm ZagRepeat$/,/^(/s/k (XzFun idx addr H root) t H m/k t (XzFun idx addr H root) H m/' ZagRepeat
mutate local-repeat-repeat-save '/^(thm ZagRepeat$/,/^(/s/CxReadNow pick H (addr H i) t/CxReadNow pick H (addr E i) t/' ZagRepeat
mutate local-repeat-repeat-order '/^(thm ZagRepeat$/,/^(/s/RwTrans memo t w read value/RwTrans memo t w value read/' ZagRepeat
mutate local-repeat-repeat-arm '/^(thm ZagRepeat$/,/^(/s/next present again P/nat present again P/' ZagRepeat
mutate local-repeat-repeat-heap '/^(thm ZagRepeat$/,/^(/s/end (fn X RwAddr b BiI x MsWord (R X))/end (fn X RwAddr b BiI x MsWord (R H))/' ZagRepeat
mutate local-repeat-sound-first '/^(thm ZagSound$/,/^(/s/stride frame local paired reads seen nat/stride frame local paired reads st nat/' ZagSound
mutate local-repeat-sound-bound '/^(thm ZagSound$/,/^(/s/serial prev test nat cache bound/serial prev test nat cache older/' ZagSound
mutate local-repeat-sound-domain '/^(thm ZagSound$/,/^(/s/name older domain depthNat run/name older domain nat run/' ZagSound
mutate local-repeat-sound-next '/^(thm ZagSound$/,/^(/s/mux same depthNat absent run next again P/mux same depthNat absent run next run P/' ZagSound
mutate local-repeat-sound-cache '/^(thm ZagSound$/,/^(/s/keep (ZafCache view tree scoped) saved/keep (ZafCache view tree test) saved/' ZagSound
mutate local-repeat-sound-typed '/^(thm ZagSound$/,/^(/s/equal (ZafHit view tree test H root) typed/equal (ZafHit view tree test E root) typed/' ZagSound
mutate under-local-hit-lookup '/^(thm ZahHit$/,/^(/s/McTypeLookup S x y ptr/McTypeLookup S y x ptr/' ZahHit
mutate under-local-hit-rules '/^(thm ZahHit$/,/^(/s/MmWitness D I W C Q rules/MmWitness D I C W Q rules/' ZahHit
mutate under-local-hit-local '/^(thm ZahHit$/,/^(/s/Q rules) local/Q rules) rules/' ZahHit
mutate under-local-store-key '/^(thm ZahStore$/,/^(/s/T McI x y decode/T McW x y decode/' ZahStore
mutate under-local-store-src '/^(thm ZahStore$/,/^(/s/edit source target/edit target source/' ZahStore
mutate under-local-store-under '/^(thm ZahStore$/,/^(/s/under I W C Q rules local/under I W C Q rules hits/' ZahStore
mutate under-local-point-copy '/^(thm ZahPoint$/,/^(/s/aligned i fits nz present/aligned (idx root) fits nz present/' ZahPoint
mutate under-local-point-frame '/^(thm ZahPoint$/,/^(/s/local H G same/local G H same/' ZahPoint
mutate under-local-point-column '/^(thm ZahPoint$/,/^(/s/eq (McPointer McTypeAt (view G) root)/eq (McPointer McHeadAt (view G) root)/' ZahPoint
mutate under-local-weaken-fresh '/^(thm ZahWeaken$/,/^(/s/extend k x y fresh/extend k y x fresh/' ZahWeaken
mutate under-local-weaken-type '/^(thm ZahWeaken$/,/^(/s/lift McI x y/lift McW x y/' ZahWeaken
mutate under-local-weaken-head '/^(thm ZahWeaken$/,/^(/s/(w x y ptr)/(i x y ptr)/' ZahWeaken
mutate under-local-weaken-cmp '/^(thm ZahWeaken$/,/^(/s/(won j x y) (c j x y hit yes)/(won j y x) (c j x y hit yes)/' ZahWeaken
mutate under-local-step-view '/^(thm ZahStep$/,/^(/s/ZahWeaken S T (rel O) (rel B)/ZahWeaken T S (rel O) (rel B)/' ZahStep
mutate under-local-step-base '/^(thm ZahStep$/,/^(/s/left (O I W C) (I KNil (BqConst v) A) weak/right (O I W C) (I KNil (BqConst v) A) weak/' ZahStep
mutate under-local-step-old '/^(thm ZahStep$/,/^(/s/right live (open O) old/left live (open O) old/' ZahStep
mutate under-local-enter-order '/^(thm ZahEnter$/,/^(/s/ZahStep D A v d X Y old/ZahStep D A v d Y X old/' ZahEnter
mutate under-local-enter-premise '/^(thm ZahEnter$/,/^(/s/step X Y prefix/step X Y old/' ZahEnter
mutate under-local-edit-exit '/^(thm ZahEdit$/,/^(/s/H m ok branch/H n ok branch/' ZahEdit
mutate under-local-edit-bound '/^(thm ZahEdit$/,/^(/s/writes bound/writes fits/' ZahEdit
mutate under-local-edit-key '/^(thm ZahEdit$/,/^(/s/pick root t H m ok save/pick t root H m ok save/' ZahEdit
mutate under-local-track-typed '/^(thm ZahTrack$/,/^(/s/edit (live root seen) (live t st) typed/edit (live t st) (live root seen) typed/' ZahTrack
mutate under-local-track-prefix '/^(thm ZahTrack$/,/^(/s/McKeep S T prefix root src/McKeep T S prefix root src/' ZahTrack
mutate under-local-track-reach '/^(thm ZahTrack$/,/^(/s/S T initial path/S T path initial/' ZahTrack
mutate under-local-sound-edit '/^(thm ZahSound$/,/^(/s/depthNat absent run writes/depthNat absent again writes/' ZahSound
mutate under-local-sound-domain '/^(thm ZahSound$/,/^(/s/(d S t) qx qt/(d S t) qt qx/' ZahSound
mutate under-local-sound-point '/^(thm ZahSound$/,/^(/s/local second reads liveRoot present/local paired reads liveRoot present/' ZahSound
mutate under-local-sound-memo '/^(thm ZahSound$/,/^(/s/McBack t v result/McBack v t result/' ZahSound
mutate under-local-sound-reach '/^(thm ZahSound$/,/^(/s/ZahHit D A u d T root v reached stored/ZahHit D A u d T root v initial stored/' ZahSound
mutate under-local-sound-hit '/^(thm ZahSound$/,/^(/s/RwTrans memo t v read result/RwTrans memo t v read equal/' ZahSound
mutate binder-stack-base-rules '/^(thm ZaiBase$/,/^(/s/under I W C Q rules/under W I C Q rules/' ZaiBase
mutate binder-stack-base-empty '/^(thm ZaiBase$/,/^(/s/(fn P Prop p P p)/(fn P Prop p P P)/' ZaiBase
mutate binder-stack-step-rel '/^(thm ZaiStep$/,/^(/s/(rel B) (rel C) writes/(rel C) (rel B) writes/' ZaiStep
mutate binder-stack-step-sub '/^(thm ZaiStep$/,/^(/s/(sub I W R rules)/(sub R W I rules)/' ZaiStep
mutate binder-stack-enter-dir '/^(thm ZaiEnter$/,/^(/s/ZaiStep B C d X Y sub old/ZaiStep C B d X Y sub old/' ZaiEnter
mutate binder-stack-enter-heaps '/^(thm ZaiEnter$/,/^(/s/advance X Y prefix/advance Y X prefix/' ZaiEnter
mutate binder-stack-hit-pointer '/^(thm ZaiHit$/,/^(/s/McTypeLookup S x y ptr/McTypeLookup S y x ptr/' ZaiHit
mutate binder-stack-hit-rules '/^(thm ZaiHit$/,/^(/s/MmWitness D I W C Q rules/MmWitness D W I C Q rules/' ZaiHit
mutate binder-stack-hit-stack '/^(thm ZaiHit$/,/^(/s/rules) local/rules) rules/' ZaiHit
mutate binder-stack-store-live '/^(thm ZaiStore$/,/^(/s/edit source target/edit target source/' ZaiStore
mutate binder-stack-store-tag '/^(thm ZaiStore$/,/^(/s/S T McI x y decode/S T McW x y decode/' ZaiStore
mutate binder-stack-store-stack '/^(thm ZaiStore$/,/^(/s/Q rules local/Q rules hits/' ZaiStore
mutate binder-stack-lam-stack '/^(thm ZaiLam$/,/^(/s/A) stack local/A) local stack/' ZaiLam
mutate binder-stack-lam-sort '/^(thm ZaiLam$/,/^(/s/head I W C Q rules stack/head W I C Q rules stack/' ZaiLam
mutate binder-stack-lam-body '/^(thm ZaiLam$/,/^(/s/under A body i codomain/under A codomain i body/' ZaiLam
mutate binder-stack-lam-form '/^(thm ZaiLam$/,/^(/s/right products (And intro other) forms/left products (And intro other) forms/' ZaiLam
mutate binder-stack-limit-left '/^(thm ZaiLimit$/,/^(/s/BiLeftMax u v f free/BiRightMax u v f free/' ZaiLimit
mutate binder-stack-limit-order '/^(thm ZaiLimit$/,/^(/s/BiEarlier i b s/BiEarlier i s b/' ZaiLimit
mutate binder-stack-limit-stack '/^(thm ZaiLimit$/,/^(/s/covered i path/covered s path/' ZaiLimit
mutate binder-stack-bind-shift '/^(thm ZaiBind$/,/^(/s/k BiS X Y u quote P/k BiStay X Y u quote P/' ZaiBind
mutate binder-stack-bind-key '/^(thm ZaiBind$/,/^(/s/k BiS X Y u quote P/k BiS Y X u quote P/' ZaiBind
mutate binder-stack-bind-args '/^(thm ZaiBind$/,/^(/s/give a b first second/give a b second first/' ZaiBind
mutate binder-stack-bind-link '/^(thm ZaiBind$/,/^(/s/link (BiRefl one)/link (BiRefl BiZ)/' ZaiBind
mutate binder-stack-open-left '/^(thm ZaiOpen$/,/^(/s/BiOpenRefines inj sep L depth Y X/BiOpenRefines inj sep Y depth L X/' ZaiOpen
mutate binder-stack-open-same '/^(thm ZaiOpen$/,/^(/s/same safe (left i)/same safe (right i)/' ZaiOpen
mutate binder-stack-open-child '/^(thm ZaiOpen$/,/^(/s/child k s u v/child k s v u/' ZaiOpen
mutate binder-stack-close-depth '/^(thm ZaiClose$/,/^(/s/sep s depth T Z closed/sep depth s T Z closed/' ZaiClose
mutate binder-stack-close-local '/^(thm ZaiClose$/,/^(/s/(var j local/(var s local/' ZaiClose
mutate binder-stack-close-edge '/^(thm ZaiClose$/,/^(/s/up k b x y (inr/up k b x y (inl/' ZaiClose
mutate binder-stack-close-output '/^(thm ZaiClose$/,/^(/s/fork k b u v path/fork k b x y path/' ZaiClose
mutate binder-stack-same-copy '/^(thm ZaiSame$/,/^(/s/ZafRequote sep p atoms g j/ZafRequote sep p atoms j g/' ZaiSame
mutate binder-stack-same-new '/^(thm ZaiSame$/,/^(/s/nat row older B A/nat row older A B/' ZaiSame
mutate binder-stack-extend-index '/^(thm ZaiExtend$/,/^(/s/world i (left/world s (left/' ZaiExtend
mutate binder-stack-extend-scope '/^(thm ZaiExtend$/,/^(/s/prior lower active/prior smaller active/' ZaiExtend
mutate binder-stack-extend-quote '/^(thm ZaiExtend$/,/^(/s/prior lower quote/prior lower typed/' ZaiExtend
mutate binder-stack-extend-stack '/^(thm ZaiExtend$/,/^(/s/rules (left (G I)/rules (right (G I)/' ZaiExtend
mutate binder-stack-fork-left '/^(thm ZaiFork$/,/^(/s/inl (P X)/inr (P X)/' ZaiFork
mutate binder-stack-fork-right '/^(thm ZaiFork$/,/^(/s/inr (P X)/inl (P X)/' ZaiFork
mutate binder-stack-fork-order '/^(thm ZaiFork$/,/^(/s/child k b X Y path/child k b Y X path/' ZaiFork
mutate binder-stack-name-index '/^(thm ZaiName$/,/^(/s/var s path/var i path/' ZaiName
mutate binder-stack-name-guard '/^(thm ZaiName$/,/^(/s/inr (And (R i)/inl (And (R i)/' ZaiName
mutate binder-stack-local-world '/^(thm ZaiLocal$/,/^(/s/world i active/world BiZ active/' ZaiLocal
mutate binder-stack-local-domain '/^(thm ZaiLocal$/,/^(/s/(domain (ZaiCover R) valid)/(domain (ZaiCover R) covered)/' ZaiLocal
mutate binder-stack-local-name '/^(thm ZaiLocal$/,/^(/s/g i (g i) X x name/g i (g i) T x name/' ZaiLocal
mutate binder-stack-local-quote '/^(thm ZaiLocal$/,/^(/s/g T B t read qt/g T t B qt read/' ZaiLocal
mutate binder-stack-root-world '/^(thm ZaiRoot$/,/^(/s/empty world closed/empty closed world/' ZaiRoot
mutate binder-stack-root-quote '/^(thm ZaiRoot$/,/^(/s/read x t qx qt/read x t qt qx/' ZaiRoot
mutate binder-stack-root-type '/^(thm ZaiRoot$/,/^(/s/KxInferred D KNil x t/KxInferred D KNil t x/' ZaiRoot
mutate binder-stack-root-valid '/^(thm ZaiRoot$/,/^(/s/rank constants KNil x t typed/rank constants KNil x t infer/' ZaiRoot
mutate binder-stack-return-open '/^(thm ZaiReturn$/,/^(/s/BiZ local before opened/BiZ before local opened/' ZaiReturn
mutate binder-stack-return-scope '/^(thm ZaiReturn$/,/^(/s/body (ZaiPush G A v)/body G/' ZaiReturn
mutate binder-stack-return-close '/^(thm ZaiReturn$/,/^(/s/keys R s T Z BiZ/keys R s Z T BiZ/' ZaiReturn
mutate binder-stack-return-value '/^(thm ZaiReturn$/,/^(/s/(extended v) (run v)/(extended v) (run VEmpty)/' ZaiReturn
mutate binder-stack-across-input '/^(thm ZaiAcross$/,/^(/s/nat name value opened/nat name value closed/' ZaiAcross
mutate binder-stack-across-body '/^(thm ZaiAcross$/,/^(/s/typed v x ty qx qty/typed v ty x qty qx/' ZaiAcross
mutate binder-stack-across-env '/^(thm ZaiAcross$/,/^(/s/atoms j g serial T/atoms g j serial T/' ZaiAcross
mutate binder-stack-domain-head '/^(thm ZaiDomain$/,/^(/s/head G g R u world active/head G g R u world cover/' ZaiDomain
mutate binder-stack-domain-type '/^(thm ZaiDomain$/,/^(/s/typed A u quote qu/typed u A qu quote/' ZaiDomain
mutate binder-stack-pair-binder '/^(thm ZaiPair$/,/^(/s/g k X Y x lhs/g h X Y x lhs/' ZaiPair
mutate binder-stack-pair-domain '/^(thm ZaiPair$/,/^(/s/g X A c domain qc/g X A c domain qa/' ZaiPair
mutate binder-stack-pair-quote '/^(thm ZaiPair$/,/^(/s/checked u b qu qb/checked b u qb qu/' ZaiPair
mutate binder-stack-lambda-body '/^(thm ZaiLambda$/,/^(/s/fresh name opened closed body/fresh name opened closed infer/' ZaiLambda
mutate binder-stack-lambda-domain '/^(thm ZaiLambda$/,/^(/s/infer head known world/infer head domain world/' ZaiLambda
mutate binder-stack-lambda-intro '/^(thm ZaiLambda$/,/^(/s/ZaiLam D G A u b i/ZaiLam D G A b u i/' ZaiLambda
mutate binder-stack-lambda-quotes '/^(thm ZaiLambda$/,/^(/s/zero closed qu term0 type0/zero closed qu type0 term0/' ZaiLambda
mutate binder-stack-fields-decl '/^(thm ZaiFieldsRule$/,/^(/s/BiRev (table s) B dom/BiRev B (table s) dom/' ZaiFieldsRule
mutate binder-stack-fields-zero '/^(thm ZaiFieldsRule$/,/^(/s/opened zero closed/opened row closed/' ZaiFieldsRule
mutate binder-stack-fields-name '/^(thm ZaiFieldsRule$/,/^(/s/small fresh/small earlier/' ZaiFieldsRule
mutate binder-stack-fields-tail '/^(thm ZaiFieldsRule$/,/^(/s/head body)/head infer)/' ZaiFieldsRule
mutate binder-stack-probe-miss '/^(thm ZaiProbe$/,/^(/s/miss mid absent/miss n absent/' ZaiProbe
mutate binder-stack-probe-fields '/^(thm ZaiProbe$/,/^(/s/arm root depth k x y/arm root depth k y x/' ZaiProbe
mutate binder-stack-probe-exit '/^(thm ZaiProbe$/,/^(/s/(out G v)/(out H v)/' ZaiProbe
mutate binder-stack-probe-hit '/^(thm ZaiProbe$/,/^(/s/tree test H root stride/tree test H memo stride/' ZaiProbe
mutate binder-stack-saved-entry '/^(thm ZaiSaved$/,/^(/s/carry S H root prefix seen/carry H S root prefix seen/' ZaiSaved
mutate binder-stack-saved-slot '/^(thm ZaiSaved$/,/^(/s/writes src room/writes src fits/' ZaiSaved
mutate binder-stack-saved-prefix '/^(thm ZaiSaved$/,/^(/s/U V prefix tail/U V tail prefix/' ZaiSaved
mutate binder-stack-saved-root '/^(thm ZaiSaved$/,/^(/s/move root src/move w src/' ZaiSaved
mutate binder-stack-identity-free '/^(thm ZaiIdentity$/,/^(/s/BiEarlier BiZ a s free earlier/BiEarlier BiZ a s free free/' ZaiIdentity
mutate binder-stack-identity-open '/^(thm ZaiIdentity$/,/^(/s/(BiHit BiB BiZ L)/(BiHit BiB Pk1 L)/' ZaiIdentity
mutate binder-stack-identity-skip '/^(thm ZaiIdentity$/,/^(/s/skip BiZ B BiZ a row/skip BiZ L BiZ a row/' ZaiIdentity
mutate binder-stack-identity-body '/^(thm ZaiIdentity$/,/^(/s/table s L B (BiId L) (BiId B)/table s L B (BiId L) (BiId L)/' ZaiIdentity
mutate binder-stack-push-hyp '/^(thm ZaiPushReach$/,/^(/s/left (G I)/right (G I)/' ZaiPushReach
mutate binder-stack-push-direction '/^(thm ZaiPushReach$/,/^(/s/ZaiEnter B C d S/ZaiEnter C B d S/' ZaiPushReach
mutate binder-stack-stack-world '/^(thm ZaiStack$/,/^(/s/valid J g R world covered/valid G g R world covered/' ZaiStack
mutate binder-stack-stack-read '/^(thm ZaiStack$/,/^(/s/q (d S x) (d S y)/q (d T x) (d T y)/' ZaiStack
mutate binder-stack-stack-history '/^(thm ZaiStack$/,/^(/s/T H reached later/T H entered later/' ZaiStack
mutate binder-stack-stack-lookup '/^(thm ZaiStack$/,/^(/s/ZaiHit D J d H u w/ZaiHit D J d H w u/' ZaiStack
mutate binder-stack-pull-stable '/^(thm ZaiPull$/,/^(/s/start after prefix root seen/after start prefix root seen/' ZaiPull
mutate binder-stack-pull-syntax '/^(thm ZaiPull$/,/^(/s/BiRev (tree S root) (tree E root)/BiRev (tree E root) (tree S root)/' ZaiPull
mutate binder-stack-localrun-guard '/^(thm ZaiLocalRun$/,/^(/s/(word If12)/(word Pk9)/' ZaiLocalRun
mutate binder-stack-localrun-return '/^(thm ZaiLocalRun$/,/^(/s/root t S S mid/root root S S mid/' ZaiLocalRun
mutate binder-stack-localrun-write '/^(thm ZaiLocalRun$/,/^(/s/writes S t start st/writes S root start seen/' ZaiLocalRun
mutate binder-stack-localrun-name '/^(thm ZaiLocalRun$/,/^(/s/table serial (tree S root)/table (idx t) (tree S root)/' ZaiLocalRun
mutate binder-stack-localrun-domain '/^(thm ZaiLocalRun$/,/^(/s/(tree S t) name domain/(tree S root) name domain/' ZaiLocalRun
mutate binder-stack-binder-charge '/^(thm ZaiBinder$/,/^(/s/absent cost tag domain/absent tag cost domain/' ZaiBinder
mutate binder-stack-binder-call '/^(thm ZaiBinder$/,/^(/s/S A x ty stable/S A y ty stable/' ZaiBinder
mutate binder-stack-binder-open '/^(thm ZaiBinder$/,/^(/s/N F z t stable/N F a t stable/' ZaiBinder
mutate binder-stack-binder-fresh '/^(thm ZaiBinder$/,/^(/s/kind fresh opened body close goal/kind opened fresh body close goal/' ZaiBinder
mutate binder-stack-binder-store '/^(thm ZaiBinder$/,/^(/s/writes H v prior st/writes H t prior st/' ZaiBinder
mutate binder-stack-binder-link '/^(thm ZaiBinder$/,/^(/s/sa bridge/bridge sa/' ZaiBinder
mutate binder-stack-binder-fields '/^(thm ZaiBinder$/,/^(/s/sort second data/sort first data/' ZaiBinder
mutate binder-stack-sound-probe '/^(thm ZaiSound$/,/^(/s/cache writes/writes cache/' ZaiSound
mutate binder-stack-sound-run '/^(thm ZaiSound$/,/^(/s/back nat cases run/back nat run cases/' ZaiSound
mutate binder-stack-sound-result '/^(thm ZaiSound$/,/^(/s/S E root w stable/S E w root stable/' ZaiSound
mutate binder-stack-sound-empty '/^(thm ZaiSound$/,/^(/s/valid covered qx qt/valid covered qt qx/' ZaiSound
mutate domain-history-keep-bound '/^(thm ZajKeep$/,/^(/s/keep t r seen name (BiLe r j)/keep t j seen name (BiLe r j)/' ZajKeep
mutate domain-history-keep-read '/^(thm ZajKeep$/,/^(/s/lookup t r/lookup t j/' ZajKeep
mutate domain-history-issue-next '/^(thm ZajIssue$/,/^(/s/CxPut pick h n v/CxPut pick h j v/' ZajIssue
mutate domain-history-issue-old '/^(thm ZajIssue$/,/^(/s/BiUp r j le/BiNext r j le/' ZajIssue
mutate domain-history-issue-later '/^(thm ZajIssue$/,/^(/s/CxReadOther pick h n v r/CxReadOther pick h j v r/' ZajIssue
mutate domain-history-issue-value '/^(thm ZajIssue$/,/^(/s/CxReadNow pick h n v/CxReadNow pick h n t/' ZajIssue
mutate domain-history-issue-order '/^(thm ZajIssue$/,/^(/s/McBack t v row/McBack v t row/' ZajIssue
mutate domain-history-trace-zero '/^(thm ZajTrace$/,/^(/s/empty r t seen name (McWordEq McZero t)/empty BiZ t seen name (McWordEq McZero t)/' ZajTrace
mutate domain-history-trace-issue '/^(thm ZajTrace$/,/^(/s/pick quote X Y k v mux/pick quote Y X k v mux/' ZajTrace
mutate domain-history-empty-branch '/^(thm ZajEmpty$/,/^(/s/BiLeftMax u v f free/BiRightMax u v f free/' ZajEmpty
mutate domain-history-empty-serial '/^(thm ZajEmpty$/,/^(/s/(positive i path)/(bounded i path)/' ZajEmpty
mutate domain-history-positive-step '/^(thm ZajNoLocal$/,/^(/s/BiUp BiZ j nat/BiNext BiZ j nat/' ZajNoLocal
mutate domain-history-positive-branch '/^(thm ZajNoLocal$/,/^(/s/(my v sy (BiId Y))/(mx v sy (BiId Y))/' ZajNoLocal
mutate domain-history-positive-index '/^(thm ZajNoLocal$/,/^(/s/(var j path)/(var i path)/' ZajNoLocal
mutate domain-history-closed-count '/^(thm ZajClosed$/,/^(/s/clear (McWordEq (cell (BiS j))/clear (McWordEq (cell j)/' ZajClosed
mutate domain-history-closed-cell '/^(thm ZajClosed$/,/^(/s/(row (idx v))/(row (idx McZero))/' ZajClosed
mutate domain-history-closed-source '/^(thm ZajClosed$/,/^(/s/back layout ready trace t seen/back layout ready trace McZero seen/' ZajClosed
mutate domain-history-right-serial '/^(thm ZajRight$/,/^(/s/vars H t i ready seen syntax/vars H t BiZ ready seen syntax/' ZajRight
mutate domain-history-right-order '/^(thm ZajRight$/,/^(/s/(shape x y /(shape y x /' ZajRight
mutate domain-history-right-key '/^(thm ZajRight$/,/^(/s/(McWordEq (McR u) y)/(McWordEq (McL u) y)/' ZajRight
mutate domain-history-sort-env '/^(thm ZajSort$/,/^(/s/same (MzAgree p atoms base g)/same (MzAgree p atoms g base)/' ZajSort
mutate domain-history-sort-quote '/^(thm ZajSort$/,/^(/s/u known quote/u quote known/' ZajSort
mutate domain-history-sort-head '/^(thm ZajSort$/,/^(/s/atom KNil (KSort i)/atom KNil u/' ZajSort
mutate domain-history-table-field '/^(thm ZajTable$/,/^(/s/quote S (McR (McRow S a))/quote S (McL (McRow S a))/' ZajTable
mutate domain-history-table-index '/^(thm ZajTable$/,/^(/s/index t r seen name/index t j seen name/' ZajTable
mutate domain-history-before-live '/^(thm ZajBefore$/,/^(/s/McKeep S T tail t live/McKeep T S tail t live/' ZajBefore
mutate domain-history-before-name '/^(thm ZajBefore$/,/^(/s/tail t seen (BiSame/tail y seen (BiSame/' ZajBefore
mutate domain-history-before-field '/^(thm ZajBefore$/,/^(/s/same (fn k McKey (McWordEq (McR k) y))/same (fn k McKey (McWordEq (McL k) y))/' ZajBefore
mutate domain-history-at-parent '/^(thm ZajAt$/,/^(/s/E H t i y domains/E H y i t domains/' ZajAt
mutate domain-history-at-prefix '/^(thm ZajAt$/,/^(/s/stable A E start end/stable E A end start/' ZajAt
mutate domain-history-row-scan '/^(thm ZajRow$/,/^(/s/pre links (table q bound)/pre links (table i bound)/' ZajRow
mutate domain-history-row-slot '/^(thm ZajRow$/,/^(/s/address n) A/address q) A/' ZajRow
mutate domain-history-row-exit '/^(thm ZajRow$/,/^(/s/t record post live/t record pre live/' ZajRow
mutate domain-history-guard-call '/^(thm ZajGuard$/,/^(/s/closure k f y/closure k y f/' ZajGuard
mutate domain-history-guard-input '/^(thm ZajGuard$/,/^(/s/tables F ready/tables G ready/' ZajGuard
mutate domain-history-guard-tag '/^(thm ZajGuard$/,/^(/s/calls Pk3 f y/calls Pk2 f y/' ZajGuard
mutate domain-history-fresh-order '/^(thm ZajFresh$/,/^(/s/issued f x H l/issued x f H l/' ZajFresh
mutate domain-history-fresh-read '/^(thm ZajFresh$/,/^(/s/CxReadNow pick B slot/CxReadNow pick C slot/' ZajFresh
mutate domain-history-fresh-row '/^(thm ZajFresh$/,/^(/s/leaf C a f x/leaf C x f/' ZajFresh
mutate domain-history-domain-start '/^(thm ZajDomain$/,/^(/s/x S domains stable end/x C domains stable end/' ZajDomain
mutate domain-history-domain-serial '/^(thm ZajDomain$/,/^(/s/normal (B slot)/normal (C slot)/' ZajDomain
mutate domain-history-domain-target '/^(thm ZajDomain$/,/^(/s/shape f x (McWordEq/shape x f (McWordEq/' ZajDomain
mutate domain-history-domain-local '/^(thm ZajDomain$/,/^(/s/issued f x H l/issued x f H l/' ZajDomain
mutate domain-history-fields-name '/^(thm ZajFields$/,/^(/s/dom src dst/name src dst/' ZajFields
mutate domain-history-fields-bounds '/^(thm ZajFields$/,/^(/s/row earlier yrow small fresh/row fresh yrow small earlier/' ZajFields
mutate domain-history-fields-quote '/^(thm ZajFields$/,/^(/s/base A0 u0 x0 t0/base A0 u0 t0 x0/' ZajFields
mutate domain-history-lift-arg '/^(thm ZajLift$/,/^(/s/sim k f y F/sim k y f F/' ZajLift
mutate domain-history-lift-end '/^(thm ZajLift$/,/^(/s/issued f y G b U/issued f y G b H/' ZajLift
mutate domain-history-lift-view '/^(thm ZajLift$/,/^(/s/local H U after/local F U after/' ZajLift
mutate domain-history-leaf-live '/^(thm ZajLeaf$/,/^(/s/leaf G a f y reached/leaf G a y f reached/' ZajLeaf
mutate domain-history-leaf-heap '/^(thm ZajLeaf$/,/^(/s/leaf G a f y reached/leaf F a f y reached/' ZajLeaf
mutate domain-history-leaf-view '/^(thm ZajLeaf$/,/^(/s/local F G frame/local G F frame/' ZajLeaf
mutate domain-history-reach-calls '/^(thm ZajReach$/,/^(/s/actual origin F back events/bare origin F back events/' ZajReach
mutate domain-history-reach-history '/^(thm ZajReach$/,/^(/s/init rules events/init events rules/' ZajReach
mutate domain-history-reach-rules '/^(thm ZajReach$/,/^(/s/frame blank vars stable quiet/frame blank vars quiet stable/' ZajReach
mutate domain-history-gate-view '/^(thm ZajGate$/,/^(/s/(local S G same)/(local G S same)/' ZajGate
mutate domain-history-gate-offset '/^(thm ZajGate$/,/^(/s/copy q bound/copy j fits/' ZajGate
mutate domain-history-gate-trace '/^(thm ZajGate$/,/^(/s/ready traceG rootG/ready trace rootG/' ZajGate
mutate domain-history-end-live '/^(thm ZajEnd$/,/^(/s/McKeyKeep T U prefix root live/McKeyKeep T U prefix v live/' ZajEnd
mutate domain-history-end-slot '/^(thm ZajEnd$/,/^(/s/writes src room/writes src fits/' ZajEnd
mutate domain-history-end-exit '/^(thm ZajEnd$/,/^(/s/McEdit U (view X) put/McEdit U (view H) put/' ZajEnd
mutate domain-history-columns-offset '/^(thm ZajColumns$/,/^(/s/(copy p b2)/(copy j b1)/' ZajColumns
mutate domain-history-columns-heap '/^(thm ZajColumns$/,/^(/s/(logical G ready parent)/(logical S ready parent)/' ZajColumns
mutate domain-history-columns-reads '/^(thm ZajColumns$/,/^(/s/(reads S G together/(reads G S together/' ZajColumns
mutate domain-history-physical-serial '/^(thm ZajPhysical$/,/^(/s/tree G root serial/tree G root BiZ/' ZajPhysical
mutate domain-history-physical-seen '/^(thm ZajPhysical$/,/^(/s/shape ready parent/shape ready seen/' ZajPhysical
mutate domain-history-tagged-leaf '/^(thm ZajTagged$/,/^(/s/leaf G root x y/leaf G root y x/' ZajTagged
mutate domain-history-tagged-shape '/^(thm ZajTagged$/,/^(/s/shape x y/shape y x/' ZajTagged
mutate domain-history-tagged-key '/^(thm ZajTagged$/,/^(/s/(McWordEq (McR u) y)/(McWordEq (McL u) y)/' ZajTagged
mutate domain-history-binder-first '/^(thm ZajBinder$/,/^(/s/sa ac/ac sa/' ZajBinder
mutate domain-history-binder-second '/^(thm ZajBinder$/,/^(/s/nf tail/tail nf/' ZajBinder
mutate domain-history-binder-terminal '/^(thm ZajBinder$/,/^(/s/he last/last he/' ZajBinder
mutate domain-history-binder-step '/^(thm ZajBinder$/,/^(/s/S T table mux range normal/C T table mux range normal/' ZajBinder
mutate domain-history-binder-write '/^(thm ZajBinder$/,/^(/s/prior st) save/prior sx) save/' ZajBinder
mutate domain-history-binder-source '/^(thm ZajBinder$/,/^(/s/ch ht) sx fresh/ch ht) sz fresh/' ZajBinder
mutate domain-history-binder-evidence '/^(thm ZajBinder$/,/^(/s/left dom name both/right dom name both/' ZajBinder
mutate domain-history-binder-result '/^(thm ZajBinder$/,/^(/s/sort second data/sort first data/' ZajBinder
mutate domain-history-local-tag '/^(thm ZajLocal$/,/^(/s/reads seen tag0/reads st tag0/' ZajLocal
mutate domain-history-local-slot '/^(thm ZajLocal$/,/^(/s/se last/last se/' ZajLocal
mutate domain-history-local-input '/^(thm ZajLocal$/,/^(/s/T S root serial t S/T S t serial root S/' ZajLocal
mutate domain-history-local-field '/^(thm ZajLocal$/,/^(/s/name field start/field name start/' ZajLocal
mutate domain-history-stable-end '/^(thm ZajStable$/,/^(/s/(paired H after goal/(paired h before goal/' ZajStable
mutate domain-history-stable-start '/^(thm ZajStable$/,/^(/s/local h g start/local H g start/' ZajStable
mutate domain-history-stable-order '/^(thm ZajStable$/,/^(/s/stable g G first last/stable G g last first/' ZajStable
mutate domain-history-run-entry '/^(thm ZajRun$/,/^(/s/prior seen/trace seen/' ZajRun
mutate domain-history-run-trace '/^(thm ZajRun$/,/^(/s/mux trace goal/mux prior goal/' ZajRun
mutate domain-history-run-domain '/^(thm ZajRun$/,/^(/s/children table domains/children (fn s BiI (tree S root)) domains/' ZajRun
mutate domain-history-run-final '/^(thm ZajRun$/,/^(/s/after (PnIdentity (view E))/after (PnIdentity (view S))/' ZajRun
mutate domain-history-run-coverage '/^(thm ZajRun$/,/^(/s/valid covered qx qt/valid clear qx qt/' ZajRun
mutate domain-history-buckets-initial '/^(thm ZajBuckets$/,/^(/s/L ptr F boot ready/L ptr origin boot ready/' ZajBuckets
mutate domain-history-buckets-step '/^(thm ZajBuckets$/,/^(/s/closure kept trace/kept closure trace/' ZajBuckets
mutate domain-history-buckets-physical '/^(thm ZajBuckets$/,/^(/s/updates physical/updates history/' ZajBuckets
mutate domain-history-buckets-writes '/^(thm ZajBuckets$/,/^(/s/counter empty calls erased/counter empty calls trace/' ZajBuckets
mutate domain-history-permit-guard '/^(thm ZajPermit$/,/^(/s/tables observed/observed tables/' ZajPermit
mutate domain-history-permit-heap '/^(thm ZajPermit$/,/^(/s/project i x y F j G m v call/project i x y G j F m v call/' ZajPermit
mutate domain-history-permit-order '/^(thm ZajPermit$/,/^(/s/counter observed/observed counter/' ZajPermit
mutate domain-history-store-frame '/^(thm ZajStore$/,/^(/s/pre post live store/post pre live store/' ZajStore
mutate domain-history-store-slot '/^(thm ZajStore$/,/^(/s/N BiZ) i v/N BiZ) i t/' ZajStore
mutate domain-history-edit-value '/^(thm ZajEdit$/,/^(/s/(A j) v frame/(A j) t frame/' ZajEdit
mutate domain-history-edit-source '/^(thm ZajEdit$/,/^(/s/paired F reached result/paired (CxPut pick F (addr F j) v) reached result/' ZajEdit
mutate domain-history-writes-room '/^(thm ZajWrites$/,/^(/s/stride mux frame room/stride mux frame frame/' ZajWrites
mutate domain-history-writes-origin '/^(thm ZajWrites$/,/^(/s/apart zero empty init/apart empty zero init/' ZajWrites
mutate domain-history-sound-pre '/^(thm ZajSound$/,/^(/s/reached S start/reached E start/' ZajSound
mutate domain-history-sound-post '/^(thm ZajSound$/,/^(/s/reached E finish/reached S finish/' ZajSound
mutate domain-history-sound-store '/^(thm ZajSound$/,/^(/s/writes H root v prior/writes H v root prior/' ZajSound
mutate domain-history-sound-physical '/^(thm ZajSound$/,/^(/s/histories nodes (ZkClosed/histories nodes (ZkInitial/' ZajSound
mutate domain-history-sound-application '/^(thm ZajSound$/,/^(/s/layout clear children run/layout children clear run/' ZajSound
mutate domain-history-sound-typing '/^(thm ZajSound$/,/^(/s/rank constants qx qt/rank constants qt qx/' ZajSound
mutate synth-recursion-carry-origin '/^(thm ZakCarry$/,/^(/s/old x y ptr/old y x ptr/' ZakCarry
mutate synth-recursion-carry-target '/^(thm ZakCarry$/,/^(/s/same y dst/same x dst/' ZakCarry
mutate synth-recursion-carry-row '/^(thm ZakCarry$/,/^(/s/McKeyKeep S T prefix y here/McKeyKeep S T prefix x here/' ZakCarry
mutate synth-recursion-empty-sentinel '/^(thm ZakEmpty$/,/^(/s/only x present/only t present/' ZakEmpty
mutate synth-recursion-empty-tag '/^(thm ZakEmpty$/,/^(/s/clear Pk1 l1/clear Pk2 l1/' ZakEmpty
mutate synth-recursion-empty-key '/^(thm ZakEmpty$/,/^(/s/fields live McSyntax root/fields present McSyntax root/' ZakEmpty
mutate synth-recursion-memo-absent '/^(thm ZakMemo$/,/^(/s/(present absent/(absent present/' ZakMemo
mutate synth-recursion-memo-debit '/^(thm ZakMemo$/,/^(/s/S mid E r w/S budget E r w/' ZakMemo
mutate synth-recursion-memo-field '/^(thm ZakMemo$/,/^(/s/XzFun idx addr S root/XzArg idx addr S root/' ZakMemo
mutate synth-recursion-depth-heap '/^(thm ZakDepth$/,/^(/s/(addr S) (len S) max/(addr S) (len E) max/' ZakDepth
mutate synth-recursion-depth-charge '/^(thm ZakDepth$/,/^(/s/(PdPlus mid LuCharge budget)/(PdPlus budget LuCharge mid)/' ZakDepth
mutate synth-recursion-induct-base '/^(thm ZakInduct$/,/^(/s/BiTrans (BiS i) BiZ i below nat/BiTrans (BiS i) BiZ i nat below/' ZakInduct
mutate synth-recursion-induct-depth '/^(thm ZakInduct$/,/^(/s/child (BiDown inj (BiS j) n below)/child (BiDown inj j n below)/' ZakInduct
mutate synth-recursion-induct-limit '/^(thm ZakInduct$/,/^(/s/child (BiUp d FgLimit room)/child room/' ZakInduct
mutate synth-recursion-sort-coverage '/^(thm ZakSort$/,/^(/s/atom e path/atom c path/' ZakSort
mutate synth-recursion-sort-target '/^(thm ZakSort$/,/^(/s/second (KSort (UvSucc i))/second (KSort i)/' ZakSort
mutate synth-recursion-sort-level '/^(thm ZakSort$/,/^(/s/OzAscent D i finite/OzAscent D (UvSucc i) finite/' ZakSort
mutate synth-recursion-identity-args '/^(thm ZakIdentity$/,/^(/s/arm root depth k x y/arm root depth k y x/' ZakIdentity
mutate synth-recursion-identity-fuel '/^(thm ZakIdentity$/,/^(/s/CxExit E r w S mid/CxExit E r w S budget/' ZakIdentity
mutate synth-recursion-identity-end '/^(thm ZakIdentity$/,/^(/s/PnIdentity (view S)/PnIdentity (view E)/' ZakIdentity
mutate synth-recursion-local-read '/^(thm ZakLocal$/,/^(/s/reads seen tag0/reads st tag0/' ZakLocal
mutate synth-recursion-local-serial '/^(thm ZakLocal$/,/^(/s/S root serial t S/S t serial root S/' ZakLocal
mutate synth-recursion-local-domain '/^(thm ZakLocal$/,/^(/s/name domain/name field/' ZakLocal
mutate synth-recursion-raised-budget '/^(thm ZakRaised$/,/^(/s/give H c v below/give H mid v below/' ZakRaised
mutate synth-recursion-raised-limit '/^(thm ZakRaised$/,/^(/s/CxProceed (BiLt (idx x) ZakLimit)/CxProceed (BiLe (idx x) ZakLimit)/' ZakRaised
mutate synth-recursion-raised-node '/^(thm ZakRaised$/,/^(/s/give H c v below made saved/give H c v below saved made/' ZakRaised
mutate synth-recursion-finite-successor '/^(thm ZakFinite$/,/^(/s/UvFiniteSucc j/UvFiniteSucc i/' ZakFinite
mutate synth-recursion-finite-zero '/^(thm ZakFinite$/,/^(/s/BiSelf BiZ/BiSelf n/' ZakFinite
mutate synth-recursion-prior-direction '/^(thm ZakPrior$/,/^(/s/McPrefixes A X Y before prefix/McPrefixes A X Y prefix before/' ZakPrior
mutate synth-recursion-prior-column '/^(thm ZakPrior$/,/^(/s/McTypeAt (put McI) prefix types/McTypeAt (put McI) prefix heads/' ZakPrior
mutate synth-recursion-prior-zero '/^(thm ZakPrior$/,/^(/s/clear x y entry/clear y x entry/' ZakPrior
mutate synth-recursion-start-boot '/^(thm ZakStart$/,/^(/s/origin fixed test zero inert boot/S fixed test zero inert boot/' ZakStart
mutate synth-recursion-start-heap '/^(thm ZakStart$/,/^(/s/view fixed test origin S prefix/view fixed test S origin prefix/' ZakStart
mutate synth-recursion-start-history '/^(thm ZakStart$/,/^(/s/ZakPrior A B prep/ZakPrior B A prep/' ZakStart
mutate synth-recursion-parse-data '/^(thm ZakParse$/,/^(/s/dc dn data D zero nat setup heads/dc dn data E zero nat setup heads/' ZakParse
mutate synth-recursion-parse-table '/^(thm ZakParse$/,/^(/s/table h bound/table n bound/' ZakParse
mutate synth-recursion-parse-edit '/^(thm ZakParse$/,/^(/s/step X Y McNone old edit/step Y X McNone old edit/' ZakParse
mutate synth-recursion-move-old '/^(thm ZakMove$/,/^(/s/ZakPrior (view A) (view N)/ZakPrior (view N) (view A)/' ZakMove
mutate synth-recursion-move-stable '/^(thm ZakMove$/,/^(/s/stable A N before after growth/stable N A after before growth/' ZakMove
mutate synth-recursion-universe-heap '/^(thm ZakUniverse$/,/^(/s/prior st) save/after st) save/' ZakUniverse
mutate synth-recursion-universe-code '/^(thm ZakUniverse$/,/^(/s/ZakFinite (idx x) i code/ZakFinite (idx root) i code/' ZakUniverse
mutate synth-recursion-universe-result '/^(thm ZakUniverse$/,/^(/s/sx sv qx qv/sx sv qv qx/' ZakUniverse
mutate synth-recursion-join-order '/^(thm ZakJoin$/,/^(/s/cn P (ac P init step) step/ac P (cn P init step) step/' ZakJoin
mutate synth-recursion-join-stop '/^(thm ZakJoin$/,/^(/s/ac P init step/ac P init init/' ZakJoin
mutate synth-recursion-fork-first '/^(thm ZakFork$/,/^(/s/front fst atEnd cache/front fst ft cache/' ZakFork
mutate synth-recursion-fork-second '/^(thm ZakFork$/,/^(/s/back snd ft ready/back snd ft cache/' ZakFork
mutate synth-recursion-fork-tail '/^(thm ZakFork$/,/^(/s/tail (ZakMove view lo tree test F H/tail (ZakMove view lo tree test H F/' ZakFork
mutate synth-recursion-fork-cache '/^(thm ZakFork$/,/^(/s/ct saved one two/ct cache one two/' ZakFork
mutate synth-recursion-binder-domain '/^(thm ZakBinder$/,/^(/s/ih x S mid A j ty/ih x S j A mid ty/' ZakBinder
mutate synth-recursion-binder-body '/^(thm ZakBinder$/,/^(/s/ih z N n F b t/ih y N n F b t/' ZakBinder
mutate synth-recursion-binder-serial '/^(thm ZakBinder$/,/^(/s/initial reached sx fresh/reached initial sx fresh/' ZakBinder
mutate synth-recursion-binder-kind '/^(thm ZakBinder$/,/^(/s/base atom same quoted/base atom same same/' ZakBinder
mutate synth-recursion-step-arm '/^(thm ZakStep$/,/^(/s/marked run absent cost branch/marked run absent cost run/' ZakStep
mutate synth-recursion-step-depth '/^(thm ZakStep$/,/^(/s/arm root depth S budget E r w nat run/arm root (BiS depth) S budget E r w nat run/' ZakStep
mutate synth-recursion-step-hit '/^(thm ZakStep$/,/^(/s/cache seen back nat present run/cache seen back nat nat run/' ZakStep
mutate synth-recursion-step-local '/^(thm ZakStep$/,/^(/s/st leaf shape tag end/seen leaf shape tag end/' ZakStep
mutate synth-recursion-run-trace '/^(thm ZakRun$/,/^(/s/mux trace goal/mux prior goal/' ZakRun
mutate synth-recursion-run-prep '/^(thm ZakRun$/,/^(/s/empty blank boot prep/empty blank boot boot/' ZakRun
mutate synth-recursion-run-table '/^(thm ZakRun$/,/^(/s/after domains routes depth nat/after domains routes depth zero/' ZakRun
mutate synth-recursion-run-coverage '/^(thm ZakRun$/,/^(/s/valid covered qx qt/valid clear qx qt/' ZakRun
mutate synth-recursion-sound-parser '/^(thm ZakSound$/,/^(/s/count ZoEmpty boot parsed/count ZoEmpty boot init/' ZakSound
mutate synth-recursion-sound-memo '/^(thm ZakSound$/,/^(/s/seen writes back nat/seen issued back nat/' ZakSound
mutate synth-recursion-sound-route '/^(thm ZakSound$/,/^(/s/prep routes marked run/prep routes run marked/' ZakSound
mutate synth-recursion-ref-fuel '/^(thm ZakRef$/,/^(/s/same (A h b ok no trap)/same (A h (BiS b) ok no trap)/' ZakRef
mutate synth-recursion-ref-trap '/^(thm ZakRef$/,/^(/s/same (A h b ok no trap)/same (A h b ok no False)/' ZakRef
mutate synth-recursion-if-yes '/^(thm ZakIf$/,/^(/s/left h b ok no trap taken/right h b ok no trap taken/' ZakIf
mutate synth-recursion-if-no '/^(thm ZakIf$/,/^(/s/right h b ok no trap other/left h b ok no trap other/' ZakIf
mutate synth-recursion-calc-index '/^(thm ZakCalc$/,/^(/s/give i value/give x value/' ZakCalc
mutate synth-recursion-calc-tail '/^(thm ZakCalc$/,/^(/s/sub i h b ok no trap tail/sub y h b ok no trap tail/' ZakCalc
mutate synth-recursion-add-bound '/^(thm ZakAdd$/,/^(/s/ZakCalc CxDiff max y/ZakCalc CxDiff max x/' ZakAdd
mutate synth-recursion-add-order '/^(thm ZakAdd$/,/^(/s/ZakCalc PdPlus x y/ZakCalc PdPlus y x/' ZakAdd
mutate synth-recursion-minus-bound '/^(thm ZakMinus$/,/^(/s/ZakIf (BiLe y x)/ZakIf (BiLe x y)/' ZakMinus
mutate synth-recursion-minus-order '/^(thm ZakMinus$/,/^(/s/ZakCalc CxDiff x y/ZakCalc CxDiff y x/' ZakMinus
mutate synth-recursion-get-bound '/^(thm ZakGet$/,/^(/s/ZakIf (BiLt i len)/ZakIf (BiLt len i)/' ZakGet
mutate synth-recursion-get-index '/^(thm ZakGet$/,/^(/s/sub (h (ptr i)) h/sub (h (ptr len)) h/' ZakGet
mutate synth-recursion-send-heap '/^(thm ZakSend$/,/^(/s/give H n v/give h n v/' ZakSend
mutate synth-recursion-send-budget '/^(thm ZakSend$/,/^(/s/sub h b H n v call/sub h n H b v call/' ZakSend
mutate synth-recursion-entry-debit '/^(thm ZakEntry$/,/^(/s/(lift G mid)/(lift G old)/' ZakEntry
mutate synth-recursion-entry-offset '/^(thm ZakEntry$/,/^(/s/ZakAdd max a Pk6/ZakAdd max a Pk3/' ZakEntry
mutate synth-recursion-guard-args '/^(thm ZakGuard$/,/^(/s/(sub t d k x y)/(sub t d k y x)/' ZakGuard
mutate synth-recursion-guard-field '/^(thm ZakGuard$/,/^(/s/ZakAdd max a Pk2/ZakAdd max a Pk1/' ZakGuard
mutate synth-recursion-then-heap '/^(thm ZakLamThen$/,/^(/s/first S b H c v call/first S b E c v call/' ZakLamThen
mutate synth-recursion-then-budget '/^(thm ZakLamThen$/,/^(/s/next v H c E r w rest/next v H b E r w rest/' ZakLamThen
mutate synth-recursion-lam-domain '/^(thm ZakLam$/,/^(/s/(down x)/(down y)/' ZakLam
mutate synth-recursion-lam-body '/^(thm ZakLam$/,/^(/s/(down z)/(down a)/' ZakLam
mutate synth-recursion-fold-order '/^(thm ZakFold$/,/^(/s/mono F P lower/mono P F lower/' ZakFold
mutate synth-recursion-fold-step '/^(thm ZakFold$/,/^(/s/closed t d k x y/closed t d k y x/' ZakFold
mutate synth-recursion-unfold-op '/^(thm ZakUnfold$/,/^(/s/run (op F) (mono/run F (mono/' ZakUnfold
mutate synth-recursion-unfold-sub '/^(thm ZakUnfold$/,/^(/s/mono (op F) F/mono F (op F)/' ZakUnfold
mutate synth-recursion-split-local '/^(thm ZakSplit$/,/^(/s/useB no yes/useB yes no/' ZakSplit
mutate synth-recursion-split-lam '/^(thm ZakSplit$/,/^(/s/leave C next/leave A next/' ZakSplit
mutate synth-recursion-split-sort '/^(thm ZakSplit$/,/^(/s/leave A run/leave B run/' ZakSplit
mutate synth-recursion-monotone-guard '/^(thm ZakMonotone$/,/^(/s/ZakGuard idx addr len max A B/ZakGuard idx addr len max B A/' ZakMonotone
mutate synth-recursion-monotone-body '/^(thm ZakMonotone$/,/^(/s/sub) root depth x y k/sub) root depth y x k/' ZakMonotone
mutate synth-recursion-project-unfold '/^(thm ZakProject$/,/^(/s/ZakUnfold op mono/ZakFold op mono/' ZakProject
mutate synth-recursion-project-order '/^(thm ZakProject$/,/^(/s/ZakSplit pSort pLocal/ZakSplit pLocal pSort/' ZakProject
mutate synth-recursion-project-test '/^(thm ZakProject$/,/^(/s/binders no next act/binders next no act/' ZakProject
mutate synth-recursion-recursive-heaps '/^(thm ZakRecursive$/,/^(/s/start finish seen nat/finish start seen nat/' ZakRecursive
mutate synth-recursion-recursive-fields '/^(thm ZakRecursive$/,/^(/s/layout clear parsed/layout seen parsed/' ZakRecursive
mutate synth-recursion-recursive-result '/^(thm ZakRecursive$/,/^(/s/rank constants qx qt/rank constants qt qx/' ZakRecursive
mutate product-synthesis-family-cover '/^(thm ZalFamily$/,/^(/s/local before opened/before local opened/' ZalFamily
mutate product-synthesis-family-world '/^(thm ZalFamily$/,/^(/s/body head type0 next ready qb/body head type0 world ready qb/' ZalFamily
mutate product-synthesis-family-fresh '/^(thm ZalFamily$/,/^(/s/nat yrow fresh r u qr qu/nat yrow fresh u r qr qu/' ZalFamily
mutate product-synthesis-sequence-level '/^(thm ZalSequence$/,/^(/s/F b t G q level2 H c v/F b t G q level H c v/' ZalSequence
mutate product-synthesis-sequence-store '/^(thm ZalSequence$/,/^(/s/infer z depth N n F b t second/infer z depth C n F b t second/' ZalSequence
mutate product-synthesis-lam-left '/^(thm ZalLam$/,/^(/s/(down x)/(down y)/' ZalLam
mutate product-synthesis-lam-right '/^(thm ZalLam$/,/^(/s/(down z)/(down a)/' ZalLam
mutate product-synthesis-quote-domain '/^(thm ZalQuote$/,/^(/s/B A a qa domain/B a A qa domain/' ZalQuote
mutate product-synthesis-quote-atom '/^(thm ZalQuote$/,/^(/s/(KSort i) t qr rhs/(KSort i) t rhs qr/' ZalQuote
mutate product-synthesis-successor-index '/^(thm ZalCodeSucc$/,/^(/s/rise u i (code R base rise)/rise BiZ i (code R base rise)/' ZalCodeSucc
mutate product-synthesis-successor-cut '/^(thm ZalCodeSucc$/,/^(/s/rise u i (code R base rise)/rise u UvZero (code R base rise)/' ZalCodeSucc
mutate product-synthesis-positive-zero '/^(thm ZalPositive$/,/^(/s/nz (BiRefl BiZ)/nz (BiRefl (BiS BiZ))/' ZalPositive
mutate product-synthesis-positive-cut '/^(thm ZalPositive$/,/^(/s/nonzero nz (UvPositive p)/nonzero nz (UvPositive UvZero)/' ZalPositive
mutate product-synthesis-order-inversion '/^(thm ZalOrder$/,/^(/s/BiDown inj n k le/BiDown inj k n le/' ZalOrder
mutate product-synthesis-order-step '/^(thm ZalOrder$/,/^(/s/ZalCodeSucc k t prev/ZalCodeSucc n t prev/' ZalOrder
mutate product-synthesis-strict-step '/^(thm ZalStrict$/,/^(/s/UvDown free p closed r/UvDown free q closed r/' ZalStrict
mutate product-synthesis-strict-point '/^(thm ZalStrict$/,/^(/s/UvStep q r point/UvStep p r point/' ZalStrict
mutate product-synthesis-high-chain '/^(thm ZalHigh$/,/^(/s/UvChain (UvSucc j) i j next back/UvChain (UvSucc j) i j back next/' ZalHigh
mutate product-synthesis-high-code '/^(thm ZalHigh$/,/^(/s/ZalCodeSucc v j b/ZalCodeSucc v j a/' ZalHigh
mutate product-synthesis-low-test '/^(thm ZalLow$/,/^(/s/HaWithin v u nv nu/HaWithin u v nu nv/' ZalLow
mutate product-synthesis-low-codes '/^(thm ZalLow$/,/^(/s/ZalOrder inj sep u v i j a b/ZalOrder inj sep u v i j b a/' ZalLow
mutate product-synthesis-form-level '/^(thm ZalForm$/,/^(/s/form KNil cod A body i j k/form KNil cod A body i j j/' ZalForm
mutate product-synthesis-form-stack '/^(thm ZalForm$/,/^(/s/use (ZaiPush G A v)/use G/' ZalForm
mutate product-synthesis-form-domain '/^(thm ZalForm$/,/^(/s/use G stack A i sort/use G stack A j sort/' ZalForm
mutate product-synthesis-product-domain '/^(thm ZalProduct$/,/^(/s/infer head known world cover qa/infer head known world source qa/' ZalProduct
mutate product-synthesis-product-body '/^(thm ZalProduct$/,/^(/s/term0 type0 body sort/type0 term0 body sort/' ZalProduct
mutate product-synthesis-product-level '/^(thm ZalProduct$/,/^(/s/A result h base c pi/A result j base c pi/' ZalProduct
mutate product-synthesis-step-descent '/^(thm ZalStep$/,/^(/s/mid start after seen marked run absent cost branch/mid after start seen marked run absent cost branch/' ZalStep
mutate product-synthesis-step-hit '/^(thm ZalStep$/,/^(/s/reads cache seen back nat present run/reads cache seen back nat present marked/' ZalStep
mutate product-synthesis-step-depth '/^(thm ZalStep$/,/^(/s/arm root depth S budget E r w nat run/arm root (BiS depth) S budget E r w nat run/' ZalStep
mutate product-synthesis-run-terminal '/^(thm ZalRun$/,/^(/s/handle table after domains/handle table start domains/' ZalRun
mutate product-synthesis-run-cover '/^(thm ZalRun$/,/^(/s/valid covered qx qt/valid covered qt qx/' ZalRun
mutate product-synthesis-run-cache '/^(thm ZalRun$/,/^(/s/empty blank boot prep/empty blank prep boot/' ZalRun
mutate product-synthesis-sound-trace '/^(thm ZalSound$/,/^(/s/(reached E finish)/(reached S finish)/' ZalSound
mutate product-synthesis-sound-prep '/^(thm ZalSound$/,/^(/s/empty count ZoEmpty boot parsed/empty count ZoEmpty boot run/' ZalSound
mutate product-synthesis-sound-edit '/^(thm ZalSound$/,/^(/s/preserve writes issued/preserve issued writes/' ZalSound
mutate product-synthesis-fields-first '/^(thm ZalFields$/,/^(/s/U i base c atomU quoteU/U j base c atomU quoteU/' ZalFields
mutate product-synthesis-fields-second '/^(thm ZalFields$/,/^(/s/T j base e atomT quoteT/T j base e atomU quoteT/' ZalFields
mutate product-synthesis-fields-levels '/^(thm ZalFields$/,/^(/s/headU body headT/headT body headU/' ZalFields
mutate product-synthesis-choice-high '/^(thm ZalChoice$/,/^(/s/finish u (ZalHigh/finish v (ZalHigh/' ZalChoice
mutate product-synthesis-choice-low '/^(thm ZalChoice$/,/^(/s/finish v (ZalLow/finish u (ZalLow/' ZalChoice
mutate product-synthesis-choice-budget '/^(thm ZalChoice$/,/^(/s/done (make m G q) made/done (make m G c) made/' ZalChoice
mutate product-synthesis-choice-node '/^(thm ZalChoice$/,/^(/s/(node (word HxSort) m (word BiZ)))/(node (word HxSort) u (word BiZ)))/' ZalChoice
mutate product-synthesis-layer-guard '/^(thm ZalMonotone$/,/^(/s/ZakIf first sort sort/ZakIf second sort sort/' ZalMonotone
mutate product-synthesis-layer-inclusion '/^(thm ZalMonotone$/,/^(/s/ZakGuard idx addr len max A B sub/ZakGuard idx addr len max B A sub/' ZalMonotone
mutate product-synthesis-cases-prior '/^(thm ZalCases$/,/^(/s/usePi ns nl yes/usePi nl ns yes/' ZalCases
mutate product-synthesis-cases-lambda '/^(thm ZalCases$/,/^(/s/useLam ns nl no/useLam ns nl ns/' ZalCases
mutate product-synthesis-binder-left '/^(thm ZalBinder$/,/^(/s/ih x S mid A j ty/ih y S mid A j ty/' ZalBinder
mutate product-synthesis-binder-right '/^(thm ZalBinder$/,/^(/s/ih z N n F b t/ih z C n F b t/' ZalBinder
mutate product-synthesis-binder-chosen '/^(thm ZalBinder$/,/^(/s/syntax chosen made/syntax level made/' ZalBinder
mutate product-synthesis-binder-numeral '/^(thm ZalBinder$/,/^(/s/codeU codeV picked goal/codeV codeU picked goal/' ZalBinder
mutate product-synthesis-binder-save '/^(thm ZalBinder$/,/^(/s/start prior after seen prefix st saved/start prior after seen prefix sz saved/' ZalBinder
mutate product-synthesis-dispatch-guard '/^(thm ZalDispatch$/,/^(/s/products no next tag act/products next no tag act/' ZalDispatch
mutate product-synthesis-dispatch-local '/^(thm ZalDispatch$/,/^(/s/locals no tag act/locals no tag run/' ZalDispatch
mutate product-synthesis-dispatch-lambda '/^(thm ZalDispatch$/,/^(/s/binders no next other act/binders no next next act/' ZalDispatch
mutate product-synthesis-dispatch-sort '/^(thm ZalDispatch$/,/^(/s/sorts tag act/sorts tag run/' ZalDispatch
mutate product-synthesis-recursive-fields '/^(thm ZalRecursive$/,/^(/s/natural shape leaf facts/natural shape leaf run/' ZalRecursive
mutate product-synthesis-recursive-route '/^(thm ZalRecursive$/,/^(/s/parsed cases marked run/parsed cases run marked/' ZalRecursive
mutate product-synthesis-recursive-result '/^(thm ZalRecursive$/,/^(/s/rank constants qx qt/rank constants qt qx/' ZalRecursive
mutate context-head-beta-argument '/^(thm ZamBeta$/,/^(/s/beta KNil f a u x v/beta KNil f a u z v/' ZamBeta
mutate context-head-beta-stack '/^(thm ZamBeta$/,/^(/s/argument I W C Q rules stack/argument I W C Q rules rules/' ZamBeta
mutate context-head-let-body '/^(thm ZamLet$/,/^(/s/zeta KNil x u v/zeta KNil u x v/' ZamLet
mutate context-head-let-open '/^(thm ZamLet$/,/^(/s/opened KNil u x z v/opened KNil x u z v/' ZamLet
mutate context-head-refl-relation '/^(thm ZamRefl$/,/^(/s/atom KNil x/refl KNil x/' ZamRefl
mutate context-head-refl-result '/^(thm ZamRefl$/,/^(/s/atom KNil x/atom KNil KTop/' ZamRefl
mutate context-head-neutral-order '/^(thm ZamNeutral$/,/^(/s/neutral KNil f h x/neutral KNil h f x/' ZamNeutral
mutate context-head-neutral-stack '/^(thm ZamNeutral$/,/^(/s/first I W C Q rules stack/first I W C Q rules rules/' ZamNeutral
mutate context-head-sort-read-handle '/^(thm ZamSortRead$/,/^(/s/give u call tag value/give t call tag value/' ZamSortRead
mutate context-head-sort-read-fields '/^(thm ZamSortRead$/,/^(/s/give u call tag value/give u call value tag/' ZamSortRead
mutate context-head-sort-read-heap '/^(thm ZamSortRead$/,/^(/s/max head t F b H c w run R/max head t F b F c w run R/' ZamSortRead
mutate context-head-atom-world '/^(thm ZamReadAtom$/,/^(/s/BqAtomIn p atoms g c leaf/BqAtomIn p atoms base c leaf/' ZamReadAtom
mutate context-head-atom-reduce '/^(thm ZamReadAtom$/,/^(/s/reduce G g R x (KSort i)/reduce G g R (KSort i) x/' ZamReadAtom
mutate context-head-atom-orientation '/^(thm ZamReadAtom$/,/^(/s/BiRev (BiAtom c) V atom/BiRev V (BiAtom c) atom/' ZamReadAtom
mutate context-head-fields-levels '/^(thm ZamFields$/,/^(/s/base A0 u0 x0 t0/base A0 t0 x0 u0/' ZamFields
mutate context-head-fields-quotes '/^(thm ZamFields$/,/^(/s/quoteU term0 quoteT/quoteT term0 quoteU/' ZamFields
mutate context-head-fields-reduce '/^(thm ZamFields$/,/^(/s/headU body headT/headT body headU/' ZamFields
mutate context-head-open-cover '/^(thm ZamOpen$/,/^(/s/ZaiOpen inj sep keys R X Y Z BiZ cx cy path/ZaiOpen inj sep keys R X Y Z BiZ cy cx path/' ZamOpen
mutate context-head-open-quotes '/^(thm ZamOpen$/,/^(/s/small closed path qu qx qz/small closed path qx qu qz/' ZamOpen
mutate context-head-open-world '/^(thm ZamOpen$/,/^(/s/ZafRequote sep p atoms base g Z z0/ZafRequote sep p atoms base base Z z0/' ZamOpen
mutate context-head-let-arg '/^(thm ZamLetTree$/,/^(/s/ZamLet D G x u z v open head/ZamLet D G u x z v open head/' ZamLetTree
mutate context-head-let-call '/^(thm ZamLetTree$/,/^(/s/body G g R z world cz qz P/body G g R z world cz qx P/' ZamLetTree
mutate context-head-let-tag '/^(thm ZamLetTree$/,/^(/s/tag x u reduces/tag u x reduces/' ZamLetTree
mutate context-head-arg-atoms '/^(thm ZamArgSort$/,/^(/s/sort i base c e/sort i base e c/' ZamArgSort
mutate context-head-arg-quotes '/^(thm ZamArgSort$/,/^(/s/finite source target qx qy/finite source target qy qx/' ZamArgSort
mutate context-head-arg-name '/^(thm ZamArgLocal$/,/^(/s/local i name domain/local BiZ name domain/' ZamArgLocal
mutate context-head-arg-domain '/^(thm ZamArgLocal$/,/^(/s/local i name domain/local i domain name/' ZamArgLocal
mutate context-head-arg-type '/^(thm ZamArgument$/,/^(/s/ZakSort keys D p atoms table X A/ZakSort keys D p atoms table A X/' ZamArgument
mutate context-head-arg-local '/^(thm ZamArgument$/,/^(/s/ZaiLocal inj sep keys D p atoms table i X A/ZaiLocal inj sep keys D p atoms table i A X/' ZamArgument
mutate context-head-flat-order '/^(thm ZamFlat$/,/^(/s/give a b first second/give b a first second/' ZamFlat
mutate context-head-flat-shift '/^(thm ZamFlat$/,/^(/s/(left (-> (BiEq BiZ BiZ)/(right (-> (BiEq BiZ BiZ)/' ZamFlat
mutate context-head-stay-cover '/^(thm ZamStay$/,/^(/s/give x covered read/give x world read/' ZamStay
mutate context-head-stay-value '/^(thm ZamStay$/,/^(/s/ZamRefl D G x/ZamRefl D G KTop/' ZamStay
mutate context-head-app-child '/^(thm ZamApp$/,/^(/s/ZamNeutral D G f v x step/ZamNeutral D G f v f step/' ZamApp
mutate context-head-app-left '/^(thm ZamApp$/,/^(/s/(right (cover F) (cover X) active)/(left (cover F) (cover X) active)/' ZamApp
mutate context-head-app-code '/^(thm ZamApp$/,/^(/s/BqCtor p atoms g h BiStay/BqCtor p atoms g k BiStay/' ZamApp
mutate context-head-beta-input '/^(thm ZamBetaTree$/,/^(/s/ZamFlat inj sep keys p atoms g k F X t quoted/ZamFlat inj sep keys p atoms g k X F t quoted/' ZamBetaTree
mutate context-head-beta-type '/^(thm ZamBetaTree$/,/^(/s/typed x a qx qa/typed x u qx qu/' ZamBetaTree
mutate context-head-beta-open '/^(thm ZamBetaTree$/,/^(/s/X Y Z x u data cx cy qx qu/X Y Z x u data cx cy qu qx/' ZamBetaTree
mutate context-head-beta-result '/^(thm ZamBetaTree$/,/^(/s/second G g R z world cz qz/second G g R z world cx qx/' ZamBetaTree
mutate context-head-beta-redex '/^(thm ZamBetaTree$/,/^(/s/ZamBeta D G f a u x z v/ZamBeta D G x a u f z v/' ZamBetaTree
mutate context-head-collect-input '/^(thm ZamCollect$/,/^(/s/x y h mid ok beta P/y x h mid ok beta P/' ZamCollect
mutate context-head-collect-heap '/^(thm ZamCollect$/,/^(/s/(let u (XzArg idx addr F f)/(let u (XzArg idx addr h f)/' ZamCollect
mutate context-head-collect-open '/^(thm ZamCollect$/,/^(/s/max replace u y F k resume/max replace y u F k resume/' ZamCollect
mutate context-head-collect-depth '/^(thm ZamCollect$/,/^(/s/t depth z H j ok tail P/t (BiS depth) z H j ok tail P/' ZamCollect
mutate context-head-collect-order '/^(thm ZamCollect$/,/^(/s/paid app first lam opened second saved/paid app second lam opened first saved/' ZamCollect
mutate context-head-resume-open '/^(thm ZamResume$/,/^(/s/replace y x h mid resume/replace x y h mid resume/' ZamResume
mutate context-head-resume-budget '/^(thm ZamResume$/,/^(/s/pick rec t depth z H j ok tail/pick rec t depth z H mid ok tail/' ZamResume
mutate context-head-resume-exit '/^(thm ZamResume$/,/^(/s/give H j z L m w opened next/give H j z H m w opened next/' ZamResume
mutate context-head-cold-left '/^(thm ZamCold$/,/^(/s/below x (BiS depth) h mid F k f first/below y (BiS depth) h mid F k f first/' ZamCold
mutate context-head-cold-right '/^(thm ZamCold$/,/^(/s/below z (BiS depth) H j L m w second/below z (BiS depth) F j L m w second/' ZamCold
mutate context-head-cold-store '/^(thm ZamCold$/,/^(/s/saved (good (tree H z)) body/saved (good (tree H z)) fnc/' ZamCold
mutate context-head-zeta-enter '/^(thm ZamZeta$/,/^(/s/open next done goal/next open done goal/' ZamZeta
mutate context-head-zeta-depth '/^(thm ZamZeta$/,/^(/s/below z (BiS depth) H j L m w/below z depth H j L m w/' ZamZeta
mutate context-head-zeta-body '/^(thm ZamZeta$/,/^(/s/kind opened/kind done/' ZamZeta
mutate context-head-advance-body '/^(thm ZamAdvance$/,/^(/s/t depth h mid G n v below nat run parts/t depth h b G n v below nat run parts/' ZamAdvance
mutate context-head-advance-beta '/^(thm ZamAdvance$/,/^(/s/t depth h b G n v below nat run parts/t depth h b G n v below nat parts run/' ZamAdvance
mutate context-head-advance-hit '/^(thm ZamAdvance$/,/^(/s/below t d A j B l v old normal/below t d h j B l v old normal/' ZamAdvance
mutate context-head-advance-neutral '/^(thm ZamAdvance$/,/^(/s/app out (tree h x) (tree F f)/app out (tree h y) (tree F f)/' ZamAdvance
mutate context-head-reduction-induct '/^(thm ZamReduce$/,/^(/s/run post close nat/run post close run/' ZamReduce
mutate context-head-reduction-world '/^(thm ZamReduce$/,/^(/s/x world covered qx/x world covered qy/' ZamReduce
mutate context-head-reduction-unique '/^(thm ZamReduce$/,/^(/s/z y qz qy/y z qy qz/' ZamReduce
mutate context-head-read-call '/^(thm ZamSort$/,/^(/s/data u call tag payload/data t call tag payload/' ZamSort
mutate context-head-read-level '/^(thm ZamSort$/,/^(/s/base a atom qt/base a qt atom/' ZamSort
mutate context-head-read-trace '/^(thm ZamSort$/,/^(/s/t BiZ F b H c u (BiSelf BiZ) trace/t BiZ F b F c u (BiSelf BiZ) trace/' ZamSort
mutate context-head-binder-domain '/^(thm ZamBinder$/,/^(/s/ty A j B l level kind traceU/ty A j B l level kind traceT/' ZamBinder
mutate context-head-binder-codomain '/^(thm ZamBinder$/,/^(/s/t F b G q level2 kind2 traceT/t F b G q level kind2 traceT/' ZamBinder
mutate context-head-binder-call '/^(thm ZamBinder$/,/^(/s/ih z N n F b t/ih z C n F b t/' ZamBinder
mutate context-head-binder-chosen '/^(thm ZamBinder$/,/^(/s/syntax chosen made/syntax level made/' ZamBinder
mutate context-head-lambda-head '/^(thm ZamLambda$/,/^(/s/ty A j B l level kind traceU/ty A j C l level kind traceU/' ZamLambda
mutate context-head-lambda-sort '/^(thm ZamLambda$/,/^(/s/sort second data/sort first data/' ZamLambda
mutate context-head-lambda-child '/^(thm ZamLambda$/,/^(/s/ih x S mid A j ty/ih y S mid A j ty/' ZamLambda
mutate context-head-reduced-type '/^(thm ZamReduced$/,/^(/s/OzAscent D UvZero UvFiniteZero/OzAscent D (UvSucc UvZero) UvFiniteZero/' ZamReduced
mutate context-head-reduced-open '/^(thm ZamReduced$/,/^(/s/MlSortArgument c UvZero/MlSortArgument c (UvSucc UvZero)/' ZamReduced
mutate context-head-identity-index '/^(thm ZamIdentity$/,/^(/s/idx BiZ BiZ X (BiHit BiB BiZ X)/idx BiZ Pk1 X (BiHit BiB BiZ X)/' ZamIdentity
mutate context-head-identity-function '/^(thm ZamIdentity$/,/^(/s/ZamStay D p atoms table F/ZamStay D p atoms table X/' ZamIdentity
mutate context-head-identity-input '/^(thm ZamIdentity$/,/^(/s/finite (BiId X) (BiId A) qx qa/finite (BiId X) (BiId A) qa qx/' ZamIdentity
mutate context-head-identity-head '/^(thm ZamIdentity$/,/^(/s/z y qz target/y z target qz/' ZamIdentity
mutate context-head-dispatch-domains '/^(thm ZamDispatch$/,/^(/s/facts table domains root/facts table end root/' ZamDispatch
mutate context-head-dispatch-pi '/^(thm ZamDispatch$/,/^(/s/products no next tag act/products no next tag run/' ZamDispatch
mutate context-head-dispatch-lam '/^(thm ZamDispatch$/,/^(/s/binders no next other act/binders no next next act/' ZamDispatch
mutate context-head-recursive-data '/^(thm ZamRecursive$/,/^(/s/natural shape leaf facts/natural shape leaf run/' ZamRecursive
mutate context-head-recursive-call '/^(thm ZamRecursive$/,/^(/s/parsed cases marked run/parsed cases run marked/' ZamRecursive
mutate context-head-recursive-result '/^(thm ZamRecursive$/,/^(/s/rank constants qx qt/rank constants qt qx/' ZamRecursive
mutate head-history-fill '/^(thm ZanBoot$/,/^(/s/IaNatural dr df/IaNatural dr bf/' ZanBoot
mutate head-history-sentinel '/^(thm ZanBoot$/,/^(/s/only x present/only y present/' ZanBoot
mutate head-history-empty-slot '/^(thm ZanBoot$/,/^(/s/(McHeadAt (view H) x) y/(McTypeAt (view H) x) y/' ZanBoot
mutate head-history-carry-live '/^(thm ZanCarry$/,/^(/s/McKeep S T prefix/McKeep T S prefix/' ZanCarry
mutate head-history-carry-key '/^(thm ZanCarry$/,/^(/s/McKeyKeep S T prefix/McKeyKeep T S prefix/' ZanCarry
mutate head-history-carry-order '/^(thm ZanCarry$/,/^(/s/stable H E prior after/stable H E after prior/' ZanCarry
mutate head-history-projection '/^(thm ZanPointer$/,/^(/s/(right (RwView m/(left (RwView m/' ZanPointer
mutate head-history-offset '/^(thm ZanPointer$/,/^(/s/F S i pre bound/F S (FsSix (idx t)) pre bound/' ZanPointer
mutate head-history-pointer '/^(thm ZanPointer$/,/^(/s/FxHeadHit raw idx flag S t v/FxHeadHit raw idx flag S v t/' ZanPointer
mutate head-history-read-word '/^(thm ZanPointer$/,/^(/s/(F i) v saved read/(F i) v read saved/' ZanPointer
mutate head-history-guard '/^(thm ZanRead$/,/^(/s/probe h b ok nat run P/probe G b ok nat run P/' ZanRead
mutate head-history-budget '/^(thm ZanRead$/,/^(/s/miss h mid ok read P/miss h b ok read P/' ZanRead
mutate head-history-bound '/^(thm ZanRead$/,/^(/s/give mid paid bound hit/give mid paid room hit/' ZanRead
mutate head-history-miss '/^(thm ZanRead$/,/^(/s/present zero P/present loose P/' ZanRead
mutate head-history-depth '/^(thm ZanGrow$/,/^(/s/JzGrow step t depth h b G n v/JzGrow step t d h b G n v/' ZanGrow
mutate head-history-heaps '/^(thm ZanGrow$/,/^(/s/hit d A j B l/hit d B j A l/' ZanGrow
mutate head-history-budgets '/^(thm ZanGrow$/,/^(/s/hit d A j B l/hit d A l B j/' ZanGrow
mutate head-history-nonzero '/^(thm ZanGrow$/,/^(/s/old slot nz/old nz slot/' ZanGrow
mutate head-history-trees '/^(thm ZanGrow$/,/^(/s/slot nz src dst/slot nz dst src/' ZanGrow
mutate head-history-move-target '/^(thm ZanMove$/,/^(/s/tree H y) (tree E y) dst move/tree H x) (tree E y) dst move/' ZanMove
mutate head-history-move-source '/^(thm ZanMove$/,/^(/s/prefix x source/prefix y source/' ZanMove
mutate head-history-move-old '/^(thm ZanMove$/,/^(/s/old x d A a B b y prior/old x d B a A b y prior/' ZanMove
mutate head-history-move-live '/^(thm ZanMove$/,/^(/s/prefix target goal/prefix source goal/' ZanMove
mutate head-history-edit-field '/^(thm ZanEdit$/,/^(/s/McSetPointer S T McHeadAt/McSetPointer S T McTypeAt/' ZanEdit
mutate head-history-edit-key '/^(thm ZanEdit$/,/^(/s/grow (McExtend S T)/grow (McExtend T S)/' ZanEdit
mutate head-history-edit-hit '/^(thm ZanEdit$/,/^(/s/cache x y saved/cache y x saved/' ZanEdit
mutate head-history-edit-write '/^(thm ZanEdit$/,/^(/s/insert x y written nz/insert y x written nz/' ZanEdit
mutate head-history-edit-prefix '/^(thm ZanEdit$/,/^(/s/stable before after prefix old/stable after before prefix old/' ZanEdit
mutate head-history-add-old '/^(thm ZanPost$/,/^(/s/keep x i F j G k y old/keep x i F k G j y old/' ZanPost
mutate head-history-add-budget '/^(thm ZanPost$/,/^(/s/give d A a E b nat/give d A a E a nat/' ZanPost
mutate head-history-add-call '/^(thm ZanPost$/,/^(/s/call run target/run call target/' ZanPost
mutate head-history-add-source '/^(thm ZanPost$/,/^(/s/stable A E before after prefix t source/stable A E before after prefix v source/' ZanPost
mutate head-history-add-result '/^(thm ZanPost$/,/^(/s/BiId (tree E v)/BiId (tree A v)/' ZanPost
mutate head-history-history-empty '/^(thm ZanHistory$/,/^(/s/empty x y hit/empty y x hit/' ZanHistory
mutate head-history-history-clear '/^(thm ZanHistory$/,/^(/s/clear x y entry/clear y x entry/' ZanHistory
mutate head-history-history-post '/^(thm ZanHistory$/,/^(/s/ZanPost view lo tree head trace prev/ZanPost view lo tree trace head prev/' ZanHistory
mutate head-history-history-cost '/^(thm ZanHistory$/,/^(/s/nat call run (cache E next)/nat run call (cache E next)/' ZanHistory
mutate head-history-history-slot '/^(thm ZanHistory$/,/^(/s/next (McOne McW t v) stable/next (McOne McI t v) stable/' ZanHistory
mutate head-history-history-seen '/^(thm ZanHistory$/,/^(/s/stable start after prefix src dst/stable start after prefix dst src/' ZanHistory
mutate head-history-lookup-paid '/^(thm ZanLookup$/,/^(/s/give mid paid done/give b paid done/' ZanLookup
mutate head-history-lookup-row '/^(thm ZanLookup$/,/^(/s/stride range layout live syntax/stride range layout syntax live/' ZanLookup
mutate head-history-lookup-actual '/^(thm ZanLookup$/,/^(/s/bound (RwId memo) nz/bound (RwId v) nz/' ZanLookup
mutate head-history-lookup-heap '/^(thm ZanLookup$/,/^(/s/at N ptr S (view S) t memo/at N ptr G (view S) t memo/' ZanLookup
mutate head-history-hit-log '/^(thm ZanHit$/,/^(/s/zero inert boot stable path/zero inert boot stable run/' ZanHit
mutate head-history-hit-fuel '/^(thm ZanHit$/,/^(/s/depth S b S mid memo d A j B l/depth S b S mid memo d A l B j/' ZanHit
mutate head-history-hit-call '/^(thm ZanHit$/,/^(/s/normal old (RwId memo) nz/normal earlier (RwId memo) nz/' ZanHit
mutate head-history-hit-heaps '/^(thm ZanHit$/,/^(/s/stride range layout cache seen nat/stride range layout cache seen nz/' ZanHit
mutate head-history-hit-result '/^(thm ZanHit$/,/^(/s/(RwId memo) nz src dst/(RwId memo) nz dst src/' ZanHit
mutate head-history-evidence-decoder '/^(thm ZanEvidence$/,/^(/s/decode u w active tag payload/decode w u active tag payload/' ZanEvidence
mutate head-history-evidence-level '/^(thm ZanEvidence$/,/^(/s/tag payload P/payload tag P/' ZanEvidence
mutate head-history-evidence-reading '/^(thm ZanEvidence$/,/^(/s/give base a atom quoted run/give base a atom quoted old/' ZanEvidence
mutate head-history-evidence-depth '/^(thm ZanEvidence$/,/^(/s/past origin t BiZ S b G n u/past origin t Pk1 S b G n u/' ZanEvidence
mutate head-history-sort-trace '/^(thm ZanSort$/,/^(/s/frame S ready/frame G ready/' ZanSort
mutate head-history-sort-size '/^(thm ZanSort$/,/^(/s/stride range layout seen nz decode/stride range layout seen nz run/' ZanSort
mutate head-history-sort-out '/^(thm ZanSort$/,/^(/s/t S b G n w run/t S b G n t run/' ZanSort
mutate head-history-sort-table '/^(thm ZanSort$/,/^(/s/miss past origin levels t S b G n w/miss past origin levels t G b S n w/' ZanSort
mutate head-publication-lift-child '/^(thm ZaoLift$/,/^(/s/inside x i A j B k y child P closed/inside x i B j A k y child P closed/' ZaoLift
mutate head-publication-lift-budget '/^(thm ZaoLift$/,/^(/s/t depth h b H n v run/t depth h n H b v run/' ZaoLift
mutate head-publication-lift-relation '/^(thm ZaoLift$/,/^(/s/(closed rec/(closed P/' ZaoLift
mutate head-publication-induct-lift '/^(thm ZaoInduct$/,/^(/s/ZaoLift step rec inside/ZaoLift step rec proven/' ZaoInduct
mutate head-publication-induct-advance '/^(thm ZaoInduct$/,/^(/s/advance rec inside proven/advance rec proven inside/' ZaoInduct
mutate head-publication-induct-budget '/^(thm ZaoInduct$/,/^(/s/advance rec inside proven x i A j B k y parent/advance rec inside proven x i A k B j y parent/' ZaoInduct
mutate head-publication-induct-intersection '/^(thm ZaoInduct$/,/^(/s/(run both/(run post/' ZaoInduct
mutate head-publication-cases-guard '/^(thm ZaoCases$/,/^(/s/probe S b ok nat run P/probe S n ok nat run P/' ZaoCases
mutate head-publication-cases-debit '/^(thm ZaoCases$/,/^(/s/a miss S mid ok read P/a miss S b ok read P/' ZaoCases
mutate head-publication-cases-hit '/^(thm ZaoCases$/,/^(/s/(hot mid)/(hot b)/' ZaoCases
mutate head-publication-cases-heap '/^(thm ZaoCases$/,/^(/s/branch S mid ok load P/branch G mid ok load P/' ZaoCases
mutate head-publication-cases-zero '/^(thm ZaoCases$/,/^(/s/cold mid paid zero fields/cold mid paid loose fields/' ZaoCases
mutate head-publication-leaf-store '/^(thm ZaoLeaf$/,/^(/s/max (idx t) t S mid ok run/max (idx t) t S b ok run/' ZaoLeaf
mutate head-publication-leaf-budget '/^(thm ZaoLeaf$/,/^(/s/t d S b G n v S mid t past/t d S mid G n v S mid t past/' ZaoLeaf
mutate head-publication-leaf-prefix '/^(thm ZaoLeaf$/,/^(/s/PnIdentity (view S)/PnIdentity (view G)/' ZaoLeaf
mutate head-publication-leaf-result '/^(thm ZaoLeaf$/,/^(/s/ZamStay D p atoms table (tree S t)/ZamStay D p atoms table (tree S v)/' ZaoLeaf
mutate head-publication-leaf-bound '/^(thm ZaoLeaf$/,/^(/s/path bound saved call/path saved bound call/' ZaoLeaf
mutate head-publication-beta-operands '/^(thm ZaoBeta$/,/^(/s/t depth x y h mid ok beta P/t depth y x h mid ok beta P/' ZaoBeta
mutate head-publication-beta-body '/^(thm ZaoBeta$/,/^(/s/let u (XzArg idx addr F f)/let u (XzArg idx addr h f)/' ZaoBeta
mutate head-publication-beta-budget '/^(thm ZaoBeta$/,/^(/s/max replace u y F k resume body P/max replace u y F mid resume body P/' ZaoBeta
mutate head-publication-beta-recursion '/^(thm ZaoBeta$/,/^(/s/t depth z H j ok tail P/t depth y H j ok tail P/' ZaoBeta
mutate head-publication-beta-bound '/^(thm ZaoBeta$/,/^(/s/second bound saved/second at2 saved/' ZaoBeta
mutate head-publication-let-opening '/^(thm ZaoLet$/,/^(/s/max replace y x h mid resume/max replace x y h mid resume/' ZaoLet
mutate head-publication-let-operands '/^(thm ZaoLet$/,/^(/s/t depth x y h mid ok run/t depth y x h mid ok run/' ZaoLet
mutate head-publication-let-recursion '/^(thm ZaoLet$/,/^(/s/t depth z H j ok tail P/t depth x H j ok tail P/' ZaoLet
mutate head-publication-let-budget '/^(thm ZaoLet$/,/^(/s/give H j z L m w opened/give H j z L j w opened/' ZaoLet
mutate head-publication-let-output '/^(thm ZaoLet$/,/^(/s/give H j z L m w opened/give H j z L m z opened/' ZaoLet
mutate head-publication-edit-value '/^(thm ZaoEdit$/,/^(/s/pick ptr H size i v/pick ptr H size i t/' ZaoEdit
mutate head-publication-edit-room '/^(thm ZaoEdit$/,/^(/s/room H t v ready/room H v t ready/' ZaoEdit
mutate head-publication-edit-ready '/^(thm ZaoEdit$/,/^(/s/(pair (lo E) delta after/(pair (lo E) delta ready/' ZaoEdit
mutate head-publication-edit-buffers '/^(thm ZaoEdit$/,/^(/s/(FbAt ptr H) (FbAt ptr E) S U t v/(FbAt ptr E) (FbAt ptr H) S U t v/' ZaoEdit
mutate head-publication-edit-source '/^(thm ZaoEdit$/,/^(/s/before post live store links clean/before post value store links clean/' ZaoEdit
mutate head-publication-edit-projection '/^(thm ZaoEdit$/,/^(/s/(right (EzEdit/(left (EzEdit/' ZaoEdit
mutate head-publication-start-base '/^(thm ZaoStart$/,/^(/s/base))/clear))/' ZaoStart
mutate head-publication-start-empty '/^(thm ZaoStart$/,/^(/s/origin origin ZanEmpty/origin origin head/' ZaoStart
mutate head-publication-start-trace '/^(thm ZaoStart$/,/^(/s/head trace origin origin ZanEmpty/trace head origin origin ZanEmpty/' ZaoStart
mutate head-publication-record-budget '/^(thm ZaoRecord$/,/^(/s/store H E prev t d A a b v/store H E prev t d A b a v/' ZaoRecord
mutate head-publication-record-prefix '/^(thm ZaoRecord$/,/^(/s/edit start whole src/edit start prefix src/' ZaoRecord
mutate head-publication-record-seen '/^(thm ZaoRecord$/,/^(/s/whole src dst nat/whole dst src nat/' ZaoRecord
mutate head-publication-record-call '/^(thm ZaoRecord$/,/^(/s/dst nat call run/dst nat run call/' ZaoRecord
mutate head-publication-record-path '/^(thm ZaoRecord$/,/^(/s/path P base clear store/path P base store clear/' ZaoRecord
mutate head-publication-silence-heap '/^(thm ZaoSilence$/,/^(/s/silent H G past put/silent G H past put/' ZaoSilence
mutate head-publication-silence-clear '/^(thm ZaoSilence$/,/^(/s/before after edit clear/before after edit after/' ZaoSilence
mutate head-publication-silence-prefix '/^(thm ZaoSilence$/,/^(/s/(view S) A B prefix step/(view S) A B step prefix/' ZaoSilence
mutate head-publication-silence-store '/^(thm ZaoSilence$/,/^(/s/old P empty silent store/old P empty store silent/' ZaoSilence
mutate head-publication-initial-log '/^(thm ZaoInitial$/,/^(/s/ZaoStart view lo head trace origin/ZaoStart view lo head trace S/' ZaoInitial
mutate head-publication-initial-heap '/^(thm ZaoInitial$/,/^(/s/origin origin S ZanEmpty quiet/origin S origin ZanEmpty quiet/' ZaoInitial
mutate head-publication-initial-prefix '/^(thm ZaoInitial$/,/^(/s/(right (McPrefix (view origin)/(left (McPrefix (view origin)/' ZaoInitial
mutate head-publication-initial-trace '/^(thm ZaoInitial$/,/^(/s/ZaoSilence view lo head trace/ZaoSilence view lo trace head/' ZaoInitial
mutate head-publication-publish-write '/^(thm ZaoPublish$/,/^(/s/write H t w after src ready/write H w t after src ready/' ZaoPublish
mutate head-publication-publish-carry '/^(thm ZaoPublish$/,/^(/s/ZanCarry view lo tree H E w/ZanCarry view lo tree H E t/' ZaoPublish
mutate head-publication-publish-call '/^(thm ZaoPublish$/,/^(/s/dst nat exact proof/dst nat call proof/' ZaoPublish
mutate head-publication-publish-budget '/^(thm ZaoPublish$/,/^(/s/ZanAdd prev t d S b E m w/ZanAdd prev t d S b E n w/' ZaoPublish
mutate head-publication-publish-heap '/^(thm ZaoPublish$/,/^(/s/ZanAdd prev t d S b E m w/ZanAdd prev t d S b H m w/' ZaoPublish
mutate head-publication-publish-result '/^(thm ZaoPublish$/,/^(/s/dst proof log/dst result log/' ZaoPublish
mutate head-publication-resume-quiet '/^(thm ZaoResume$/,/^(/s/F H past quiet path goal/F L past quiet path goal/' ZaoResume
mutate head-publication-resume-depth '/^(thm ZaoResume$/,/^(/s/below z (BiS d) H j/below z d H j/' ZaoResume
mutate head-publication-resume-mark '/^(thm ZaoResume$/,/^(/s/after ready marked log goal/after ready child log goal/' ZaoResume
mutate head-publication-resume-history '/^(thm ZaoResume$/,/^(/s/t d S b G n v L m w next/t d S b G n v L m w past/' ZaoResume
mutate head-publication-resume-lift '/^(thm ZaoResume$/,/^(/s/output (lift result) history/output result history/' ZaoResume
mutate head-publication-resume-prefix '/^(thm ZaoResume$/,/^(/s/(view L) start grow/(view L) prefix grow/' ZaoResume
mutate head-publication-warm-index '/^(thm ZaoWarm$/,/^(/s/index S past path t memo/index S past path memo t/' ZaoWarm
mutate head-publication-warm-bound '/^(thm ZaoWarm$/,/^(/s/slot S t before seen bound nz/slot S t before seen nz bound/' ZaoWarm
mutate head-publication-warm-history '/^(thm ZaoWarm$/,/^(/s/give past before/give head before/' ZaoWarm
mutate head-publication-warm-source '/^(thm ZaoWarm$/,/^(/s/(dst (good (tree S t))/(dst (good (tree A t))/' ZaoWarm
mutate head-publication-warm-result '/^(thm ZaoWarm$/,/^(/s/(good X (tree B memo))/(good X (tree S memo))/' ZaoWarm
mutate head-publication-access-handles '/^(thm ZaoAccess$/,/^(/s/ZanPointer raw key flag word idx at N ptr S U t v/ZanPointer raw key flag word idx at N ptr S U v t/' ZaoAccess
mutate head-publication-access-live '/^(thm ZaoAccess$/,/^(/s/stride range layout live/stride range layout zero/' ZaoAccess
mutate head-publication-access-value '/^(thm ZaoAccess$/,/^(/s/syntax bound (RwId v)/syntax bound (RwId t)/' ZaoAccess
mutate head-publication-access-offset '/^(thm ZaoAccess$/,/^(/s/let i (FxFive (idx t))/let i (FgThird (idx t))/' ZaoAccess
mutate head-publication-sort-handle '/^(thm ZaoSort$/,/^(/s/proven t BiZ S b G n u/proven t BiZ S b G n w/' ZaoSort
mutate head-publication-sort-mark '/^(thm ZaoSort$/,/^(/s/marked u call/marked w call/' ZaoSort
mutate head-publication-sort-start '/^(thm ZaoSort$/,/^(/s/head good origin S quiet/head good origin G quiet/' ZaoSort
mutate head-publication-sort-tag '/^(thm ZaoSort$/,/^(/s/decode u w active tag field/decode u w active field tag/' ZaoSort
mutate head-publication-sort-quote '/^(thm ZaoSort$/,/^(/s/table U V result/table V U result/' ZaoSort
mutate head-publication-quote-source '/^(thm ZaoQuote$/,/^(/s/good J g R x world covered qx/good J g R y world covered qx/' ZaoQuote
mutate head-publication-quote-tree '/^(thm ZaoQuote$/,/^(/s/p atoms g V z y qz qy/p atoms g U z y qz qy/' ZaoQuote
mutate head-publication-quote-witness '/^(thm ZaoQuote$/,/^(/s/V z y qz qy/V z y qy qz/' ZaoQuote
mutate head-publication-quote-reduction '/^(thm ZaoQuote$/,/^(/s/(ZaiHead D J x) reduces/(ZaiHead D J y) reduces/' ZaoQuote
mutate head-publication-indexboot-slot '/^(thm ZaoIndexBoot$/,/^(/s/tree max slot L ptr head/tree max L slot ptr head/' ZaoIndexBoot
mutate head-publication-indexboot-origin '/^(thm ZaoIndexBoot$/,/^(/s/origin S past zero inert/S origin past zero inert/' ZaoIndexBoot
mutate head-publication-indexboot-log '/^(thm ZaoIndexBoot$/,/^(/s/origin S past zero inert/origin S head zero inert/' ZaoIndexBoot
mutate head-publication-indexboot-call '/^(thm ZaoIndexBoot$/,/^(/s/slot L ptr head (ZaoTrace tree good)/slot L ptr past (ZaoTrace tree good)/' ZaoIndexBoot
mutate head-publication-binding-child '/^(thm ZaoBinding$/,/^(/s/inside z (BiS d) H j/inside z (BiS d) S j/' ZaoBinding
mutate head-publication-binding-log '/^(thm ZaoBinding$/,/^(/s/(PnIdentity (view S)) path/(PnIdentity (view H)) path/' ZaoBinding
mutate head-publication-binding-open '/^(thm ZaoBinding$/,/^(/s/tag open rest/tag open run/' ZaoBinding
mutate head-publication-binding-order '/^(thm ZaoBinding$/,/^(/s/table c (tree S x) (tree S y)/table c (tree S y) (tree S x)/' ZaoBinding
mutate head-publication-binding-result '/^(thm ZaoBinding$/,/^(/s/bound done call/bound done child/' ZaoBinding
mutate head-publication-application-first '/^(thm ZaoApplication$/,/^(/s/first past (BiNext BiZ d nat)/first head (BiNext BiZ d nat)/' ZaoApplication
mutate head-publication-application-mark '/^(thm ZaoApplication$/,/^(/s/before funSeen funMark path/before seen funMark path/' ZaoApplication
mutate head-publication-application-history '/^(thm ZaoApplication$/,/^(/s/stable write before seen nat prefix log/stable write before seen nat prefix path/' ZaoApplication
mutate head-publication-application-domain '/^(thm ZaoApplication$/,/^(/s/tag open arg actual rest/tag open arg function rest/' ZaoApplication
mutate head-publication-application-body '/^(thm ZaoApplication$/,/^(/s/inside z (BiS d) H j/inside z (BiS d) F j/' ZaoApplication
mutate head-publication-application-operands '/^(thm ZaoApplication$/,/^(/s/table c h (tree S x) (tree S y)/table c h (tree S y) (tree S x)/' ZaoApplication
mutate head-publication-run-producer '/^(thm ZaoRun$/,/^(/s/ZaoLift step rec inside/ZaoLift step rec below/' ZaoRun
mutate head-publication-run-hit '/^(thm ZaoRun$/,/^(/s/slot index before seen path bound nz done/slot index before seen path bound nz run/' ZaoRun
mutate head-publication-run-guard '/^(thm ZaoRun$/,/^(/s/call paid zero goal/call paid seen goal/' ZaoRun
mutate head-publication-run-open '/^(thm ZaoRun$/,/^(/s/path (binding isLet) reduce call/path (binding isLet) reduce run/' ZaoRun
mutate head-publication-run-recursion '/^(thm ZaoRun$/,/^(/s/(application skip isApp) reduce call/(application skip isApp) reduce branch/' ZaoRun
mutate head-publication-run-leaf '/^(thm ZaoRun$/,/^(/s/nat path leaf call/nat path leaf run/' ZaoRun
mutate head-publication-frame-boot '/^(thm ZaoFrame$/,/^(/s/origin zero inert boot stable/origin zero inert boot frame/' ZaoFrame
mutate head-publication-frame-write '/^(thm ZaoFrame$/,/^(/s/lo pick H t v/lo pick H v t/' ZaoFrame
mutate head-publication-frame-read '/^(thm ZaoFrame$/,/^(/s/addr view lo stride frame/addr view lo stride room/' ZaoFrame
mutate head-publication-sound-head '/^(thm ZaoSound$/,/^(/s/tree head origin mark word/tree mark origin head word/' ZaoSound
mutate head-publication-sound-offset '/^(thm ZaoSound$/,/^(/s/tree max slot L ptr/tree max L slot ptr/' ZaoSound
mutate head-publication-sound-body '/^(thm ZaoSound$/,/^(/s/origin mark zero inert boot stable/origin mark zero inert boot frame/' ZaoSound
mutate head-path-history-seed '/^(thm ZapHistory$/,/^(/s/give ZanEmpty (ZaoStart/give head (ZaoStart/' ZapHistory
mutate head-path-history-origin '/^(thm ZapHistory$/,/^(/s/ZaoStart view lo head trace origin/ZaoStart view lo head trace S/' ZapHistory
mutate head-path-history-quiet '/^(thm ZapHistory$/,/^(/s/origin H G past quiet old/origin G H past quiet old/' ZapHistory
mutate head-path-history-prefix '/^(thm ZapHistory$/,/^(/s/(right (McPrefix (view H)/(left (McPrefix (view H)/' ZapHistory
mutate head-path-history-budget '/^(thm ZapHistory$/,/^(/s/proven t d H b G n v/proven t d H n G b v/' ZapHistory
mutate head-path-history-mark '/^(thm ZapHistory$/,/^(/s/nat ready seen marked old/nat ready seen call old/' ZapHistory
mutate head-path-history-past '/^(thm ZapHistory$/,/^(/s/v call past nat/v call ZanEmpty nat/' ZapHistory
mutate head-path-history-updated '/^(thm ZapHistory$/,/^(/s/give next updated/give past updated/' ZapHistory
mutate head-path-init-origin '/^(thm ZapInit$/,/^(/s/silent origin S base quiet/silent S S base quiet/' ZapInit
mutate head-path-init-exit '/^(thm ZapInit$/,/^(/s/silent origin S base quiet/silent origin origin base quiet/' ZapInit
mutate head-path-init-evidence '/^(thm ZapInit$/,/^(/s/silent origin S base quiet/silent origin S quiet base/' ZapInit
mutate head-path-next-heap '/^(thm ZapNext$/,/^(/s/step t d S b G n u/step t d G b S n u/' ZapNext
mutate head-path-next-budget '/^(thm ZapNext$/,/^(/s/step t d S b G n u/step t d S n G b u/' ZapNext
mutate head-path-next-prefix '/^(thm ZapNext$/,/^(/s/path P base silent step/path P base step silent/' ZapNext
mutate head-path-next-visible '/^(thm ZapNext$/,/^(/s/nat before seen marked call/nat seen before marked call/' ZapNext
mutate head-path-next-mark '/^(thm ZapNext$/,/^(/s/nat before seen marked call/nat before seen call marked/' ZapNext
mutate head-path-sort-history '/^(thm ZapSort$/,/^(/s/origin mark S proven path/origin mark G proven path/' ZapSort
mutate head-path-sort-log '/^(thm ZapSort$/,/^(/s/call past (BiSelf BiZ)/call ZanEmpty (BiSelf BiZ)/' ZapSort
mutate head-path-sort-mark '/^(thm ZapSort$/,/^(/s/approved (marked u call)/approved (marked w call)/' ZapSort
mutate head-path-sort-payload '/^(thm ZapSort$/,/^(/s/decode u w active tag field/decode u w active field tag/' ZapSort
mutate head-path-sort-quote '/^(thm ZapSort$/,/^(/s/table U V result/table V U result/' ZapSort
mutate head-path-sort-budget '/^(thm ZapSort$/,/^(/s/origin mark t BiZ S b G n u/origin mark t BiZ S n G b u/' ZapSort
mutate head-path-sort-call '/^(thm ZapSort$/,/^(/s/before seen approved call/before seen approved approved/' ZapSort
mutate head-path-read-field '/^(thm ZapRead$/,/^(/s/frame S t safe seen bound nz/frame S v safe seen bound nz/' ZapRead
mutate head-path-read-log '/^(thm ZapRead$/,/^(/s/origin mark S proven path P/origin mark S proven data P/' ZapRead
mutate head-path-read-producer '/^(thm ZapRead$/,/^(/s/stable log t v field/stable log v t field/' ZapRead
mutate head-path-read-boot '/^(thm ZapRead$/,/^(/s/ptr head trace origin S past/ptr head trace S origin past/' ZapRead
mutate head-path-read-head '/^(thm ZapRead$/,/^(/s/D p atoms table origin mark zero/D p atoms table origin head zero/' ZapRead
mutate head-path-sound-input '/^(thm ZapSound$/,/^(/s/levels t S b G n w/levels t G b S n w/' ZapSound
mutate head-path-sound-output '/^(thm ZapSound$/,/^(/s/levels t S b G n w/levels t S b G n t/' ZapSound
mutate head-path-sound-room '/^(thm ZapSound$/,/^(/s/stable stride choice frame room data/stable stride choice frame frame data/' ZapSound
mutate head-path-sound-boot '/^(thm ZapSound$/,/^(/s/origin mark zero inert boot stable/origin mark zero inert frame stable/' ZapSound
mutate head-path-sound-heap '/^(thm ZapSound$/,/^(/s/tree head origin mark word/tree head S mark word/' ZapSound
mutate synth-history-binder-calls '/^(thm ZaqBinder$/,/^(/s/domain kind fresh opened body kind2 picked save/body kind fresh opened domain kind2 picked save/' ZaqBinder
mutate synth-history-binder-domain-site '/^(thm ZaqBinder$/,/^(/s/domain kind atU bc openQ entry/domain kind atT bc openQ entry/' ZaqBinder
mutate synth-history-binder-body-history '/^(thm ZaqBinder$/,/^(/s/okN okF sz mz body openedPath/okN okF sz mz body entry/' ZaqBinder
mutate synth-history-binder-body-site '/^(thm ZaqBinder$/,/^(/s/secondPath atT kind2 goal/secondPath atU kind2 goal/' ZaqBinder
mutate synth-history-binder-body-level '/^(thm ZaqBinder$/,/^(/s/use t F b G q level2 secondPath/use t F b G q level secondPath/' ZaqBinder
mutate synth-history-binder-tail-history '/^(thm ZaqBinder$/,/^(/s/skip G H pickedPath finishQ/skip G H secondPath finishQ/' ZaqBinder
mutate synth-history-binder-store '/^(thm ZaqBinder$/,/^(/s/stores root v H c E r w/stores root t H c E r w/' ZaqBinder
mutate synth-history-binder-mark '/^(thm ZaqBinder$/,/^(/s/nat mz openedPath/nat mz secondPath/' ZaqBinder
mutate synth-history-binder-choice '/^(thm ZaqBinder$/,/^(/s/node levels level level2 G q H c v codeU codeV picked/node levels level2 level G q H c v codeV codeU picked/' ZaqBinder
mutate synth-history-binder-recursion '/^(thm ZaqBinder$/,/^(/s/okN okF sz childZ body/okN okF sz childX body/' ZaqBinder
mutate synth-history-binder-body-type '/^(thm ZaqBinder$/,/^(/s/(test (tree N z) (tree F t)) second/(test (tree N z) (tree F t)) first/' ZaqBinder
mutate synth-history-binder-selected-sort '/^(thm ZaqBinder$/,/^(/s/syntax chosen made/syntax level2 made/' ZaqBinder
mutate synth-history-lambda-open '/^(thm ZaqLambda$/,/^(/s/domain kind fresh opened body close save/domain kind fresh close body opened save/' ZaqLambda
mutate synth-history-lambda-domain-site '/^(thm ZaqLambda$/,/^(/s/depth x S mid A j ty B l level C N/depth x S mid A j t B l level C N/' ZaqLambda
mutate synth-history-lambda-site-proof '/^(thm ZaqLambda$/,/^(/s/domain kind atU bc openQ entry/domain kind kind bc openQ entry/' ZaqLambda
mutate synth-history-lambda-quiet-order '/^(thm ZaqLambda$/,/^(/s/atU bc openQ entry goal/atU openQ bc entry goal/' ZaqLambda
mutate synth-history-lambda-body-input '/^(thm ZaqLambda$/,/^(/s/travel z N n F b t/travel z C n F b t/' ZaqLambda
mutate synth-history-lambda-close-history '/^(thm ZaqLambda$/,/^(/s/skip F H secondPath finishQ/skip F H openedPath finishQ/' ZaqLambda
mutate synth-history-lambda-store-history '/^(thm ZaqLambda$/,/^(/s/skip H E lastPath/skip H E secondPath/' ZaqLambda
mutate synth-history-lambda-mark '/^(thm ZaqLambda$/,/^(/s/nat mz openedPath/nat mz entry/' ZaqLambda
mutate synth-history-lambda-recursion '/^(thm ZaqLambda$/,/^(/s/okA sx childX domain/okA sx childZ domain/' ZaqLambda
mutate synth-history-lambda-serial '/^(thm ZaqLambda$/,/^(/s/let serial (BiS (idx (B slot)))/let serial (BiS (idx (C slot)))/' ZaqLambda
mutate synth-history-lambda-domain-type '/^(thm ZaqLambda$/,/^(/s/(test (tree S x) (tree A ty)) first/(test (tree S x) (tree A ty)) second/' ZaqLambda
mutate synth-history-lambda-body-type '/^(thm ZaqLambda$/,/^(/s/sort second data/sort first data/' ZaqLambda
mutate synth-history-travel-history '/^(thm ZaqTravel$/,/^(/s/left (hist E)/left (hist S)/' ZaqTravel
mutate synth-history-travel-heap '/^(thm ZaqTravel$/,/^(/s/mid start after seen marked run/mid after start seen marked run/' ZaqTravel
mutate synth-history-travel-call '/^(thm ZaqTravel$/,/^(/s/mid start after seen marked run/mid start after seen run marked/' ZaqTravel
mutate synth-history-travel-budget '/^(thm ZaqTravel$/,/^(/s/r w mid start after/r w budget start after/' ZaqTravel
mutate synth-history-travel-projection '/^(thm ZaqTravel$/,/^(/s/left (hist E)/right (hist E)/' ZaqTravel
mutate synth-history-combine-travel '/^(thm ZaqCombine$/,/^(/s/view lo hist mark back travel/view lo hist mark back branches/' ZaqCombine
mutate synth-history-combine-depth '/^(thm ZaqCombine$/,/^(/s/preserve (BiS depth) (BiNext BiZ depth nat)/preserve depth nat/' ZaqCombine
mutate synth-history-combine-budget '/^(thm ZaqCombine$/,/^(/s/let result (branches root depth S budget E r w mid/let result (branches root depth S mid E r w budget/' ZaqCombine
mutate synth-history-combine-mark '/^(thm ZaqCombine$/,/^(/s/start after seen marked run absent/start after seen entry run absent/' ZaqCombine
mutate synth-history-combine-history '/^(thm ZaqCombine$/,/^(/s/marked run absent cost branch deeper path/marked run absent cost branch deeper start/' ZaqCombine
mutate synth-history-combine-induction '/^(thm ZaqCombine$/,/^(/s/result nat ih/result nat deeper/' ZaqCombine
mutate synth-history-combine-projection '/^(thm ZaqCombine$/,/^(/s/right (hist E)/left (hist E)/' ZaqCombine
mutate synth-history-root-depth '/^(thm ZaqRoot$/,/^(/s/pair (BiNat d) (And call path) nat/pair (BiNat b) (And call path) nat/' ZaqRoot
mutate synth-history-root-budget '/^(thm ZaqRoot$/,/^(/s/let call (mark t d S b E n v)/let call (mark t d S n E b v)/' ZaqRoot
mutate synth-history-root-result '/^(thm ZaqRoot$/,/^(/s/let call (mark t d S b E n v)/let call (mark t d S b E n t)/' ZaqRoot
mutate synth-history-root-origin '/^(thm ZaqRoot$/,/^(/s/ZapInit view hs head S active S/ZapInit view hs head E active S/' ZaqRoot
mutate synth-history-root-active '/^(thm ZaqRoot$/,/^(/s/ZapInit view hs head S active S/ZapInit view hs head S mark S/' ZaqRoot
mutate synth-history-start-boot '/^(thm ZaqStart$/,/^(/s/view max slot L ptr origin zero inert boot/view max slot L ptr S zero inert boot/' ZaqStart
mutate synth-history-start-pointer '/^(thm ZaqStart$/,/^(/s/origin zero inert boot x y/origin zero inert boot y x/' ZaqStart
mutate synth-history-start-parser '/^(thm ZaqStart$/,/^(/s/at view max slot L ptr origin S/at view max slot L ptr S origin/' ZaqStart
mutate synth-history-start-bound '/^(thm ZaqStart$/,/^(/s/at view max slot L ptr origin S/at view max L slot ptr origin S/' ZaqStart
mutate synth-history-start-read '/^(thm ZaqStart$/,/^(/s/zero count clear boot parsed x y current/zero count clear boot parsed y x current/' ZaqStart
mutate synth-history-dispatch-store '/^(thm ZaqDispatch$/,/^(/s/writes H root v prior src/writes H v root prior src/' ZaqDispatch
mutate synth-history-dispatch-budget '/^(thm ZaqDispatch$/,/^(/s/facts table domains root depth S budget E r w mid/facts table domains root depth S mid E r w budget/' ZaqDispatch
mutate synth-history-dispatch-fields '/^(thm ZaqDispatch$/,/^(/s/root depth k x y S mid E r w branch goal/root depth k y x S mid E r w branch goal/' ZaqDispatch
mutate synth-history-dispatch-sort '/^(thm ZaqDispatch$/,/^(/s/levels root x S mid E r w skip stores/levels root y S mid E r w skip stores/' ZaqDispatch
mutate synth-history-dispatch-local '/^(thm ZaqDispatch$/,/^(/s/root depth k x y S mid E r w skip stores/root depth k x x S mid E r w skip stores/' ZaqDispatch
mutate synth-history-dispatch-product '/^(thm ZaqDispatch$/,/^(/s/products no next tag act/products next no tag act/' ZaqDispatch
mutate synth-history-dispatch-lambda '/^(thm ZaqDispatch$/,/^(/s/binders no next other act/binders no other next act/' ZaqDispatch
mutate synth-history-dispatch-history '/^(thm ZaqDispatch$/,/^(/s/pair (hist E) need nextPath/pair (hist S) need nextPath/' ZaqDispatch
mutate synth-history-recursive-seed '/^(thm ZaqRecursive$/,/^(/s/slot L ptr limit sizes scan bare law/slot L ptr limit sizes scan actual law/' ZaqRecursive
mutate synth-history-recursive-parser '/^(thm ZaqRecursive$/,/^(/s/ZoFlag word idx at view max slot L ptr origin S/ZoFlag word idx at view max slot L ptr origin E/' ZaqRecursive
mutate synth-history-recursive-reads '/^(thm ZaqRecursive$/,/^(/s/table S hot levels steady initial/table E hot levels steady initial/' ZaqRecursive
mutate synth-history-recursive-terminal '/^(thm ZaqRecursive$/,/^(/s/site D p atoms levels E/site D p atoms levels S/' ZaqRecursive
mutate synth-history-recursive-heap '/^(thm ZaqRecursive$/,/^(/s/stable quiet start finish seen nat/stable quiet finish start seen nat/' ZaqRecursive
mutate synth-history-recursive-mark '/^(thm ZaqRecursive$/,/^(/s/ZaqRoot view hs head hot mark root/ZaqRoot view hs head mark hot root/' ZaqRecursive
mutate synth-history-recursive-budget '/^(thm ZaqRecursive$/,/^(/s/S budget E r w nat marked/S r E budget w nat marked/' ZaqRecursive
mutate synth-history-recursive-quotation '/^(thm ZaqRecursive$/,/^(/s/code M g x0 t0/code M g t0 x0/' ZaqRecursive
mutate physical-history-apart-length '/^(thm ZarApart$/,/^(/s/i (at (counts k) BiZ)/i (at (counts k) L)/' ZarApart
mutate physical-history-apart-slot '/^(thm ZarApart$/,/^(/s/BiNe slot (places k i)/BiNe slot (places k slot)/' ZarApart
mutate physical-history-apart-bucket '/^(thm ZarApart$/,/^(/s/BiNe (ptr j) (places k i)/BiNe (ptr i) (places k i)/' ZarApart
mutate physical-history-apart-live '/^(thm ZarApart$/,/^(/s/right data (ZuOn live F G)/left data (ZuOn live F G)/' ZarApart
mutate physical-history-apart-scan '/^(thm ZarApart$/,/^(/s/scan F G count natural law heads outer/scan G F count natural law heads outer/' ZarApart
mutate physical-history-apart-transport '/^(thm ZarApart$/,/^(/s/BiSym (last F) (last G) peak claim/BiSym (last G) (last F) peak claim/' ZarApart
mutate physical-history-apart-witness '/^(thm ZarApart$/,/^(/s/apart G i ready/apart F i reached/' ZarApart
mutate physical-history-binder-domain '/^(thm ZarBinder$/,/^(/s/links A j ty B l level/links A j t B l level/' ZarBinder
mutate physical-history-binder-body '/^(thm ZarBinder$/,/^(/s/N n z F b t G q level2 H c v/N n x F b t G q level2 H c v/' ZarBinder
mutate physical-history-binder-order '/^(thm ZarBinder$/,/^(/s/domain kind fresh opened body kind2/body kind fresh opened domain kind2/' ZarBinder
mutate physical-history-binder-local '/^(thm ZarBinder$/,/^(/s/x B l C m a ready fresh/x B l C m a nodes fresh/' ZarBinder
mutate physical-history-binder-open '/^(thm ZarBinder$/,/^(/s/node y a C m N n z nodes opened/node y a B m N n z nodes opened/' ZarBinder
mutate physical-history-binder-levels '/^(thm ZarBinder$/,/^(/s/node level level2 G q H c v ready/node level2 level G q H c v ready/' ZarBinder
mutate physical-history-binder-node '/^(thm ZarBinder$/,/^(/s/ready nodes picked/ready ready picked/' ZarBinder
mutate physical-history-binder-reached '/^(thm ZarBinder$/,/^(/s/(move local)) okF sx sz/(move okA)) okF sx sz/' ZarBinder
mutate physical-history-binder-mark '/^(thm ZarBinder$/,/^(/s/mx ac (ZarPrep view lo C N path) mz/mz ac (ZarPrep view lo C N path) mx/' ZarBinder
mutate physical-history-binder-sites '/^(thm ZarBinder$/,/^(/s/atU atT (locals/atT atU (locals/' ZarBinder
mutate physical-history-binder-trail '/^(thm ZarBinder$/,/^(/s/ZarMove view lo G H back/ZarMove view lo F H back/' ZarBinder
mutate physical-history-binder-result '/^(thm ZarBinder$/,/^(/s/liveRoot st syntax/st liveRoot syntax/' ZarBinder
mutate physical-history-lambda-domain '/^(thm ZarLambda$/,/^(/s/links A j ty B l level/links A j ty B mid level/' ZarLambda
mutate physical-history-lambda-body '/^(thm ZarLambda$/,/^(/s/N n z F b t H c v/N n z F b ty H c v/' ZarLambda
mutate physical-history-lambda-order '/^(thm ZarLambda$/,/^(/s/domain kind fresh opened body close/body kind fresh opened domain close/' ZarLambda
mutate physical-history-lambda-local '/^(thm ZarLambda$/,/^(/s/x B l C m a ready fresh/x B l C m a nodes fresh/' ZarLambda
mutate physical-history-lambda-argument '/^(thm ZarLambda$/,/^(/s/node y a C m N n z nodes opened/node a y C m N n z nodes opened/' ZarLambda
mutate physical-history-lambda-node '/^(thm ZarLambda$/,/^(/s/H c v nodes close/H c v ready close/' ZarLambda
mutate physical-history-lambda-close '/^(thm ZarLambda$/,/^(/s/node x t a F b H c v nodes/node x ty a F b H c v nodes/' ZarLambda
mutate physical-history-lambda-reached '/^(thm ZarLambda$/,/^(/s/ZarMove view lo F H back okF/ZarMove view lo F H back okA/' ZarLambda
mutate physical-history-lambda-mark '/^(thm ZarLambda$/,/^(/s/mx ac (ZarPrep view lo C N path) mz/mz ac (ZarPrep view lo C N path) mx/' ZarLambda
mutate physical-history-lambda-prep '/^(thm ZarLambda$/,/^(/s/ZarPrep view lo F H back/ZarPrep view lo F H path/' ZarLambda
mutate physical-history-lambda-fresh '/^(thm ZarLambda$/,/^(/s/locals (word Pk3) x B l C m a fresh/locals (word Pk3) y B l C m a fresh/' ZarLambda
mutate physical-history-lambda-result '/^(thm ZarLambda$/,/^(/s/liveRoot st syntax/st liveRoot syntax/' ZarLambda
mutate physical-history-permit-scan '/^(thm ZarPermit$/,/^(/s/ZoIndex inj sep idx scan hi addr len slot ptr L/ZoIndex inj sep idx scan hi addr len L ptr slot/' ZarPermit
mutate physical-history-permit-column '/^(thm ZarPermit$/,/^(/s/right (SzRoom raw key ZoFlag/left (SzRoom raw key ZoFlag/' ZarPermit
mutate physical-history-permit-counter '/^(thm ZarPermit$/,/^(/s/move (quiet F ready fits)/move (quiet G ready fits)/' ZarPermit
mutate physical-history-permit-convert '/^(thm ZarPermit$/,/^(/s/pick max limit alpha beta cutoff big bound back/pick max limit beta alpha cutoff big bound back/' ZarPermit
mutate physical-history-permit-storage '/^(thm ZarPermit$/,/^(/s/origin addr rows capacity slot bare/origin addr capacity rows slot bare/' ZarPermit
mutate physical-history-permit-project '/^(thm ZarPermit$/,/^(/s/project i x y F j G m v call/project i y x F j G m v call/' ZarPermit
mutate physical-history-permit-buckets '/^(thm ZarPermit$/,/^(/s/mux separate edits boot closure kept/mux separate edits boot kept closure/' ZarPermit
mutate physical-history-permit-guard '/^(thm ZarPermit$/,/^(/s/stride frame closure tables observed back ZoEmpty/stride frame closure tables observed back blank/' ZarPermit
mutate physical-history-start-base '/^(thm ZarStart$/,/^(/s/base))/step))/' ZarStart
mutate physical-history-start-origin '/^(thm ZarStart$/,/^(/s/A RwAddr P JzSafe base (P A)/A RwAddr P JzSafe base (P (fn i BiI McZero))/' ZarStart
mutate physical-history-join-order '/^(thm ZarJoin$/,/^(/s/second P (first P base step) step/first P (second P base step) step/' ZarJoin
mutate physical-history-join-middle '/^(thm ZarJoin$/,/^(/s/second P (first P base step)/second P base/' ZarJoin
mutate physical-history-join-step '/^(thm ZarJoin$/,/^(/s/first P base step/first P base base/' ZarJoin
mutate physical-history-step-heap '/^(thm ZarStep$/,/^(/s/step F H base before/step H F base before/' ZarStep
mutate physical-history-step-closure '/^(thm ZarStep$/,/^(/s/closed k x y F b H c w before run/closed k x y F b H c w before call/' ZarStep
mutate physical-history-step-budget '/^(thm ZarStep$/,/^(/s/closed k x y F b H c w/closed k x y F c H b w/' ZarStep
mutate physical-history-step-operands '/^(thm ZarStep$/,/^(/s/blank k x y F b H c w run/blank k y x F b H c w run/' ZarStep
mutate physical-history-step-guard '/^(thm ZarStep$/,/^(/s/blank k x y F b H c w run/blank k x y F b H c w call/' ZarStep
mutate physical-history-silence-column '/^(thm ZarSilence$/,/^(/s/put McW x y/put McI x y/' ZarSilence
mutate physical-history-silence-order '/^(thm ZarSilence$/,/^(/s/step F H McNone prior/step H F McNone prior/' ZarSilence
mutate physical-history-silence-exit '/^(thm ZarSilence$/,/^(/s/prior start end edit/prior start start edit/' ZarSilence
mutate physical-history-silence-heap '/^(thm ZarSilence$/,/^(/s/prior (P F) start (lo F)/prior (P H) start (lo F)/' ZarSilence
mutate physical-history-prep-column '/^(thm ZarPrep$/,/^(/s/put McI x y/put McW x y/' ZarPrep
mutate physical-history-prep-state '/^(thm ZarPrep$/,/^(/s/path (fn H RwAddr (P (view H))) base/path (fn H RwAddr (P (view A))) base/' ZarPrep
mutate physical-history-prep-order '/^(thm ZarPrep$/,/^(/s/step (view F) (view H) McNone/step (view H) (view F) McNone/' ZarPrep
mutate physical-history-prep-edit '/^(thm ZarPrep$/,/^(/s/McNone prior edit/McNone prior prior/' ZarPrep
mutate physical-history-move-entry '/^(thm ZarMove$/,/^(/s/path lo ready/path (fn H RwAddr (lo A)) ready/' ZarMove
mutate physical-history-move-exit '/^(thm ZarMove$/,/^(/s/end))/start))/' ZarMove
mutate physical-history-move-log '/^(thm ZarMove$/,/^(/s/ZarSilence view lo A B path/ZarSilence view lo B A path/' ZarMove
mutate physical-history-frame-witness '/^(thm ZarFrame$/,/^(/s/frame G ready P/frame F ready P/' ZarFrame
mutate physical-history-frame-scan '/^(thm ZarFrame$/,/^(/s/scan F G count natural law heads outer/scan G F count natural law heads outer/' ZarFrame
mutate physical-history-frame-descriptor '/^(thm ZarFrame$/,/^(/s/same (need (last G)) moved/same (need (last F)) moved/' ZarFrame
mutate physical-history-frame-locality '/^(thm ZarFrame$/,/^(/s/local F G same/local G F same/' ZarFrame
mutate physical-history-frame-buffer '/^(thm ZarFrame$/,/^(/s/V S U stride rep/V S V stride rep/' ZarFrame
mutate physical-history-frame-copy '/^(thm ZarFrame$/,/^(/s/McBack (U i) (V i) (copied i lt)/McBack (V i) (U i) (copied i lt)/' ZarFrame
mutate physical-history-frame-links '/^(thm ZarFrame$/,/^(/s/base closed zero links/base closed zero closed/' ZarFrame
mutate physical-history-fresh-limit '/^(thm ZarFresh$/,/^(/s/idx max pick slot B l nat fits/idx max pick slot Y l nat fits/' ZarFresh
mutate physical-history-fresh-counter '/^(thm ZarFresh$/,/^(/s/origin B l Y l (Y slot)/origin B l Y l (B slot)/' ZarFresh
mutate physical-history-fresh-preserve '/^(thm ZarFresh$/,/^(/s/quiet B ready fits/quiet Y reached fits/' ZarFresh
mutate physical-history-fresh-update '/^(thm ZarFresh$/,/^(/s/step B Y base ready reached edit/step B Y base ready ready edit/' ZarFresh
mutate physical-history-fresh-serial '/^(thm ZarFresh$/,/^(/s/nodes k (Y slot) x Y/nodes k (B slot) x Y/' ZarFresh
mutate physical-history-fresh-budget '/^(thm ZarFresh$/,/^(/s/x Y l C m a made/x Y m C l a made/' ZarFresh
mutate physical-history-fresh-history '/^(thm ZarFresh$/,/^(/s/ZarJoin view lo B Y C first/ZarJoin view lo B B C first/' ZarFresh
mutate physical-history-hit-type '/^(thm ZarHit$/,/^(/s/(keep McTypeAt) (keep McHeadAt)/(keep McHeadAt) (keep McHeadAt)/' ZarHit
mutate physical-history-hit-head '/^(thm ZarHit$/,/^(/s/(keep McTypeAt) (keep McHeadAt)/(keep McTypeAt) (keep McTypeAt)/' ZarHit
mutate physical-history-hit-field '/^(thm ZarHit$/,/^(/s/let v (field S j)/let v (field S McZero)/' ZarHit
mutate physical-history-hit-flag '/^(thm ZarHit$/,/^(/s/let v (McStateOf S j)/let v McEmpty/' ZarHit
mutate physical-history-guard-tag '/^(thm ZarGuard$/,/^(/s/let i (idx k)/let i (idx x)/' ZarGuard
mutate physical-history-guard-budgets '/^(thm ZarGuard$/,/^(/s/observed i x y F b H c w made goal/observed i x y F c H b w made goal/' ZarGuard
mutate physical-history-guard-source '/^(thm ZarGuard$/,/^(/s/frame F ready goal/frame H ready goal/' ZarGuard
mutate physical-history-guard-reuse '/^(thm ZarGuard$/,/^(/s/ZarHit S/ZarHit U/' ZarGuard
mutate physical-history-guard-bucket '/^(thm ZarGuard$/,/^(/s/tables F ready q bound/tables F ready i bound/' ZarGuard
mutate physical-history-guard-link '/^(thm ZarGuard$/,/^(/s/let p (D q)/let p (D i)/' ZarGuard
mutate physical-history-guard-fields '/^(thm ZarGuard$/,/^(/s/tag x y l f p insert/tag y x l f p insert/' ZarGuard
mutate physical-history-guard-metadata '/^(thm ZarGuard$/,/^(/s/n tag x y l f p/n tag x y f l p/' ZarGuard
mutate physical-history-guard-new-row '/^(thm ZarGuard$/,/^(/s/idx at n S V tag x y l f p insert/idx at n S S tag x y l f p insert/' ZarGuard
mutate physical-history-head-cold '/^(thm ZarHead$/,/^(/s/before seen marked call paid cold P/before seen call marked paid cold P/' ZarHead
mutate physical-history-head-let '/^(thm ZarHead$/,/^(/s/quiet y x BiZ BiZ/quiet x y BiZ BiZ/' ZarHead
mutate physical-history-head-let-budget '/^(thm ZarHead$/,/^(/s/HmHeadLimit S mid H j z opened/HmHeadLimit S b H j z opened/' ZarHead
mutate physical-history-head-let-child '/^(thm ZarHead$/,/^(/s/binding isLet H j z L m w/binding isLet H j z H m w/' ZarHead
mutate physical-history-head-app '/^(thm ZarHead$/,/^(/s/quiet body y BiZ BiZ/quiet domain y BiZ BiZ/' ZarHead
mutate physical-history-head-app-heap '/^(thm ZarHead$/,/^(/s/HmHeadLimit F a H j z opened/HmHeadLimit S a H j z opened/' ZarHead
mutate physical-history-head-app-tag '/^(thm ZarHead$/,/^(/s/application skip isApp F a f/application isApp skip F a f/' ZarHead
mutate physical-history-head-app-mark '/^(thm ZarHead$/,/^(/s/typed open funSeen funMark/typed open funMark funSeen/' ZarHead
mutate physical-history-lift-witness '/^(thm ZarLift$/,/^(/s/paired F ready goal/paired H ready goal/' ZarLift
mutate physical-history-lift-call '/^(thm ZarLift$/,/^(/s/sim k x y F b H c w call/sim k x y F b H c w run/' ZarLift
mutate physical-history-lift-children '/^(thm ZarLift$/,/^(/s/sim k x y F b H c w/sim k y x F b H c w/' ZarLift
mutate physical-history-lift-entry '/^(thm ZarLift$/,/^(/s/local F G before/local F U before/' ZarLift
mutate physical-history-lift-exit '/^(thm ZarLift$/,/^(/s/local H U after/local H G after/' ZarLift
mutate physical-history-lift-budget '/^(thm ZarLift$/,/^(/s/blank k x y G b U c w made/blank k x y G c U b w made/' ZarLift
mutate physical-history-lift-target '/^(thm ZarLift$/,/^(/s/blank k x y G b U c w made/blank k x y G b H c w made/' ZarLift
mutate physical-history-lift-edit '/^(thm ZarLift$/,/^(/s/edit (view G) Y/edit (view F) Y/' ZarLift
mutate physical-history-reads-write '/^(thm ZarReads$/,/^(/s/rows addr view hs pick H x v/rows addr view hs pick H v x/' ZarReads
mutate physical-history-reads-index '/^(thm ZarReads$/,/^(/s/ZaqIndex view hs tree head good S stable empty/ZaqIndex view hs tree active good S stable empty/' ZarReads
mutate physical-history-reads-origin '/^(thm ZarReads$/,/^(/s/tree head S active word idx addr len max levels/tree head A active word idx addr len max levels/' ZarReads
mutate physical-history-reads-budget '/^(thm ZarReads$/,/^(/s/proven t A j B l level/proven t A l B j level/' ZarReads
mutate physical-history-reads-prior '/^(thm ZarReads$/,/^(/s/right (hs A) (path A) prior/right (hs A) (path B) prior/' ZarReads
mutate physical-history-reads-sort '/^(thm ZarReads$/,/^(/s/let sort (ZaiSort D p atoms table (tree A t)/let sort (ZaiSort D p atoms table (tree B t)/' ZarReads
mutate physical-history-reads-exit '/^(thm ZarReads$/,/^(/s/good S active B proven initial after/good S active A proven initial after/' ZarReads
mutate physical-history-reads-safety '/^(thm ZarReads$/,/^(/s/pair (hs B) (path B)/pair (hs A) (path B)/' ZarReads
mutate physical-history-skip-source '/^(thm ZarSkip$/,/^(/s/origin hot S E past quiet/origin hot E E past quiet/' ZarSkip
mutate physical-history-skip-origin '/^(thm ZarSkip$/,/^(/s/head origin hot S E past quiet/head S hot S E past quiet/' ZarSkip
mutate physical-history-skip-mark '/^(thm ZarSkip$/,/^(/s/head origin hot S E past quiet/head origin head S E past quiet/' ZarSkip
mutate physical-history-skip-safe '/^(thm ZarSkip$/,/^(/s/pair (lo E) (path E) after/pair (lo E) (path E) before/' ZarSkip
mutate physical-history-skip-exit '/^(thm ZarSkip$/,/^(/s/pair (lo E) (path E) after/pair (lo E) (path S) after/' ZarSkip
mutate physical-history-root-depth '/^(thm ZarRoot$/,/^(/s/pair (BiNat depth) (And call start) nat/pair (BiNat budget) (And call start) nat/' ZarRoot
mutate physical-history-root-budget '/^(thm ZarRoot$/,/^(/s/root depth S budget E r w nat marked/root depth S r E budget w nat marked/' ZarRoot
mutate physical-history-root-mark '/^(thm ZarRoot$/,/^(/s/ZaqRoot view lo head hot mark/ZaqRoot view lo head mark hot/' ZarRoot
mutate physical-history-root-result '/^(thm ZarRoot$/,/^(/s/let call (mark root depth S budget E r w)/let call (mark root depth S budget E r root)/' ZarRoot
mutate physical-history-root-initial '/^(thm ZarRoot$/,/^(/s/pair (lo S) path initial past/pair (lo E) path initial past/' ZarRoot
mutate physical-history-safe-history '/^(thm ZarSafe$/,/^(/s/origin mark S proven path/origin mark origin proven path/' ZarSafe
mutate physical-history-safe-call '/^(thm ZarSafe$/,/^(/s/tree head good origin mark S proven/tree mark good origin head S proven/' ZarSafe
mutate physical-history-safe-base '/^(thm ZarSafe$/,/^(/s/(lo X)) initial/(lo X)) path/' ZarSafe
mutate physical-history-safe-index '/^(thm ZarSafe$/,/^(/s/index JzCall (lo X)/index JzCall (lo S)/' ZarSafe
mutate physical-history-safe-quiet '/^(thm ZarSafe$/,/^(/s/after)/before)/' ZarSafe
mutate physical-history-safe-publish '/^(thm ZarSafe$/,/^(/s/final))))/start))))/' ZarSafe
mutate physical-history-slot-live '/^(thm ZarSlot$/,/^(/s/before slot active/before max active/' ZarSlot
mutate physical-history-slot-write '/^(thm ZarSlot$/,/^(/s/ZvSlot live D n F G pick slot/ZvSlot live D n F G pick max/' ZarSlot
mutate physical-history-slot-successor '/^(thm ZarSlot$/,/^(/s/pick slot (next (F slot)) before/pick slot (F slot) before/' ZarSlot
mutate physical-history-slot-fixed '/^(thm ZarSlot$/,/^(/s/fixed G (next (G slot))/fixed G (G slot)/' ZarSlot
mutate physical-history-slot-size '/^(thm ZarSlot$/,/^(/s/(at (counts i) BiZ) H U/(at i BiZ) H U/' ZarSlot
mutate physical-history-slot-descriptor '/^(thm ZarSlot$/,/^(/s/BiSym (last U) (last G)/BiSym (last G) (last U)/' ZarSlot
mutate physical-history-slot-view '/^(thm ZarSlot$/,/^(/s/local H U after/local H G after/' ZarSlot
mutate physical-history-slot-limit '/^(thm ZarSlot$/,/^(/s/preserve G start (same fits bound)/preserve G start bound/' ZarSlot
mutate physical-history-extend-origin '/^(thm ZarExtend$/,/^(/s/ZarJoin view lo A F H prev/ZarJoin view lo F F H prev/' ZarExtend
mutate physical-history-extend-middle '/^(thm ZarExtend$/,/^(/s/ZarJoin view lo A F H prev/ZarJoin view lo A H H prev/' ZarExtend
mutate physical-history-extend-children '/^(thm ZarExtend$/,/^(/s/nodes k x y F b H c w run/nodes k y x F b H c w run/' ZarExtend
mutate physical-history-extend-budget '/^(thm ZarExtend$/,/^(/s/nodes k x y F b H c w run/nodes k x y F c H b w run/' ZarExtend
mutate physical-history-replace-base '/^(thm ZarReplace$/,/^(/s/ZarExtend view lo node F nodes/ZarExtend view lo node H nodes/' ZarReplace
mutate physical-history-replace-input '/^(thm ZarReplace$/,/^(/s/t a i mode fuel F b H c w run/a t i mode fuel F b H c w run/' ZarReplace
mutate physical-history-replace-mode '/^(thm ZarReplace$/,/^(/s/t a i mode fuel F b H c w run/t a i fuel mode F b H c w run/' ZarReplace
mutate physical-history-replace-heap '/^(thm ZarReplace$/,/^(/s/t a i mode fuel F b H c w run/t a i mode fuel H b F c w run/' ZarReplace
mutate physical-history-replace-tree '/^(thm ZarReplace$/,/^(/s/ZarOpening path word idx addr len node keep/ZarClosing path word idx addr len node keep/' ZarReplace
mutate physical-history-open-limit '/^(thm ZarOpen$/,/^(/s/ZadOpened inj sep path word idx addr len max/ZadOpened inj sep path word idx addr len b/' ZarOpen
mutate physical-history-open-arguments '/^(thm ZarOpen$/,/^(/s/ZadOpened inj sep path word idx addr len max (KzTree (RzStep word idx addr len node)) y x/ZadOpened inj sep path word idx addr len max (KzTree (RzStep word idx addr len node)) x y/' ZarOpen
mutate physical-history-open-result '/^(thm ZarOpen$/,/^(/s/F b H c w run (ZarStart/F b H c x run (ZarStart/' ZarOpen
mutate physical-history-open-source '/^(thm ZarOpen$/,/^(/s/ZarStart view lo F/ZarStart view lo H/' ZarOpen
mutate physical-history-close-domain '/^(thm ZarClose$/,/^(/s/len node x t a keep/len node t x a keep/' ZarClose
mutate physical-history-close-local '/^(thm ZarClose$/,/^(/s/len node x t a keep/len node x a t keep/' ZarClose
mutate physical-history-close-mode '/^(thm ZarClose$/,/^(/s/ZarClosing path word idx addr len node keep/ZarOpening path word idx addr len node keep/' ZarClose
mutate physical-history-close-exit '/^(thm ZarClose$/,/^(/s/F b H c w run (ZarStart/F b F c w run (ZarStart/' ZarClose
mutate physical-history-close-budget '/^(thm ZarClose$/,/^(/s/F b H c w run (ZarStart/F c H b w run (ZarStart/' ZarClose
mutate physical-history-after-entry '/^(thm ZarAfter$/,/^(/s/closed k x y F b H c w/closed k x y H b H c w/' ZarAfter
mutate physical-history-after-exit '/^(thm ZarAfter$/,/^(/s/closed k x y F b H c w/closed k x y F b F c w/' ZarAfter
mutate physical-history-after-key '/^(thm ZarAfter$/,/^(/s/closed k x y F b H c w/closed k y x F b H c w/' ZarAfter
mutate physical-history-after-result '/^(thm ZarAfter$/,/^(/s/closed k x y F b H c w/closed k x y F b H c k/' ZarAfter
mutate physical-history-local-serial '/^(thm ZarLocal$/,/^(/s/let s (BiS (idx (B slot)))/let s (idx (B slot))/' ZarLocal
mutate physical-history-local-store '/^(thm ZarLocal$/,/^(/s/ready k (H slot) x H l C m a call/ready k (B slot) x H l C m a call/' ZarLocal
mutate physical-history-local-input '/^(thm ZarLocal$/,/^(/s/ready k (H slot) x H l C m a call/ready k (H slot) x B l C m a call/' ZarLocal
mutate physical-history-local-type '/^(thm ZarLocal$/,/^(/s/ready k (H slot) x H l C m a call/ready k (H slot) k H l C m a call/' ZarLocal
mutate physical-history-local-budget '/^(thm ZarLocal$/,/^(/s/node k x B l C m a fresh/node k x B m C l a fresh/' ZarLocal
mutate physical-history-choice-order '/^(thm ZarChoice$/,/^(/s/ZalTest (idx u) (idx v)/ZalTest (idx v) (idx u)/' ZarChoice
mutate physical-history-choice-above '/^(thm ZarChoice$/,/^(/s/yes test (finish u)/yes test (finish v)/' ZarChoice
mutate physical-history-choice-below '/^(thm ZarChoice$/,/^(/s/no (Not test) (finish v)/no (Not test) (finish u)/' ZarChoice
mutate physical-history-choice-heap '/^(thm ZarChoice$/,/^(/s/done (make m G q) made/done (make m H q) made/' ZarChoice
mutate physical-history-choice-sort '/^(thm ZarChoice$/,/^(/s/ready (word HxSort) m (word BiZ)/ready (word HxSort) u (word BiZ)/' ZarChoice
mutate physical-history-choice-trail '/^(thm ZarChoice$/,/^(/s/nodes (word HxSort) m (word BiZ) G q H c w issue/nodes (word HxSort) m (word BiZ) G q G c w issue/' ZarChoice
mutate physical-history-walk-hit '/^(thm ZarWalk$/,/^(/s/answer F b H c w done prior/answer F c H b w done prior/' ZarWalk
mutate physical-history-walk-depth '/^(thm ZarWalk$/,/^(/s/children y a (s i) close/children y a i close/' ZarWalk
mutate physical-history-walk-child '/^(thm ZarWalk$/,/^(/s/r V m v second one/r V m v second prior/' ZarWalk
mutate physical-history-walk-reuse '/^(thm ZarWalk$/,/^(/s/ZadExit P V m t H c w exit two/ZadExit P V m t H c w exit one/' ZarWalk
mutate physical-history-walk-rebuild '/^(thm ZarWalk$/,/^(/s/nodes k u v V m H c w made two/nodes k v u V m H c w made two/' ZarWalk
mutate physical-history-opening-match '/^(thm ZarOpening$/,/^(/s/let hit (KzMatch word idx k x i)/let hit (KzMatch word idx k y i)/' ZarOpening
mutate physical-history-opening-limit '/^(thm ZarOpening$/,/^(/s/BiLe (idx (data q)) i/BiLt (idx (data q)) i/' ZarOpening
mutate physical-history-opening-answer '/^(thm ZarOpening$/,/^(/s/ZadExit P X r a U n z/ZadExit P X r t U n z/' ZarOpening
mutate physical-history-opening-credit '/^(thm ZarOpening$/,/^(/s/children answer F mid H c w cases prior/children answer F b H c w cases prior/' ZarOpening
mutate physical-history-closing-bound '/^(thm ZarClosing$/,/^(/s/nodes (word Pk2) v (word BiZ)/nodes (word Pk3) v (word BiZ)/' ZarClosing
mutate physical-history-closing-serial '/^(thm ZarClosing$/,/^(/s/let o (BiS (idx a))/let o (idx a)/' ZarClosing
mutate physical-history-closing-skip '/^(thm ZarClosing$/,/^(/s/BiLt (idx (data q)) (idx (data o))/BiLt (idx (data o)) (idx (data q))/' ZarClosing
mutate physical-history-closing-fields '/^(thm ZarClosing$/,/^(/s/ZarWalk P word idx node rec t a i close fuel k x y/ZarWalk P word idx node rec t a i close fuel k y x/' ZarClosing
mutate physical-history-tail-tag '/^(thm ZarTail$/,/^(/s/nodes (word Pk8) x z G/nodes (word Pk9) x z G/' ZarTail
mutate physical-history-tail-closed '/^(thm ZarTail$/,/^(/s/nodes (word Pk8) x z G/nodes (word Pk8) x t G/' ZarTail
mutate physical-history-tail-mode '/^(thm ZarTail$/,/^(/s/repl t a BiZ Pk1 HmHeadLimit/repl t a BiZ BiZ HmHeadLimit/' ZarTail
mutate physical-history-tail-intermediate '/^(thm ZarTail$/,/^(/s/nodes (word Pk8) x z G/nodes (word Pk8) x z F/' ZarTail
mutate physical-history-save-store '/^(thm ZarSave$/,/^(/s/t v H c E r w before after/v t H c E r w before after/' ZarSave
mutate physical-history-save-budgets '/^(thm ZarSave$/,/^(/s/t v H c E r w before after/t v H r E c w before after/' ZarSave
mutate physical-history-save-mark '/^(thm ZarSave$/,/^(/s/before after source value save/before after value source save/' ZarSave
mutate physical-history-save-guard '/^(thm ZarSave$/,/^(/s/(ZaoQuiet view lo H E) after/(ZaoQuiet view lo H E) before/' ZarSave
mutate physical-history-save-direction '/^(thm ZarSave$/,/^(/s/t v H c E r w before/t v E c H r w before/' ZarSave
mutate physical-history-dispatch-sort '/^(thm ZarDispatch$/,/^(/s/(pair read alloc (sorts tag act)/(pair read alloc (sorts tag tag)/' ZarDispatch
mutate physical-history-dispatch-index '/^(thm ZarDispatch$/,/^(/s/S mid H c v made/S mid H c x made/' ZarDispatch
mutate physical-history-dispatch-sort-next '/^(thm ZarDispatch$/,/^(/s/(ZarMove view lo S H/(ZarMove view lo H S/' ZarDispatch
mutate physical-history-dispatch-pi '/^(thm ZarDispatch$/,/^(/s/(products no skip tag act)/(products skip no tag act)/' ZarDispatch
mutate physical-history-dispatch-lam '/^(thm ZarDispatch$/,/^(/s/(binders no skip other act)/(binders no other skip act)/' ZarDispatch
mutate physical-history-dispatch-pi-branch '/^(thm ZarDispatch$/,/^(/s/(ZarBinder inj sep view lo/(ZarLambda inj sep view lo/' ZarDispatch
mutate physical-history-dispatch-lam-branch '/^(thm ZarDispatch$/,/^(/s/(ZarLambda inj sep view lo/(ZarBinder inj sep view lo/' ZarDispatch
mutate physical-history-dispatch-head '/^(thm ZarDispatch$/,/^(/s/mid start after seen marked run/mid after start seen marked run/' ZarDispatch
mutate physical-history-dispatch-result '/^(thm ZarDispatch$/,/^(/s/S budget E r w mid start/S r E budget w mid start/' ZarDispatch
mutate physical-history-recursive-locality '/^(thm ZarRecursive$/,/^(/s/law stride heads local paired frame/law stride heads local paired stable/' ZarRecursive
mutate physical-history-recursive-room '/^(thm ZarRecursive$/,/^(/s/addr view max pick slot actual origin/addr view max pick slot bare origin/' ZarRecursive
mutate physical-history-recursive-array '/^(thm ZarRecursive$/,/^(/s/count natural law heads paired apart/count natural law heads paired frame/' ZarRecursive
mutate physical-history-recursive-between '/^(thm ZarRecursive$/,/^(/s/actual target local paired sim plain/actual source local paired sim plain/' ZarRecursive
mutate physical-history-recursive-physical '/^(thm ZarRecursive$/,/^(/s/slot actual closed physical/slot actual closed plain/' ZarRecursive
mutate physical-history-recursive-switch '/^(thm ZarRecursive$/,/^(/s/origin big ticks nodes/origin big quiet nodes/' ZarRecursive
mutate physical-history-recursive-heap '/^(thm ZarRecursive$/,/^(/s/origin S back start/origin S back finish/' ZarRecursive
mutate physical-history-recursive-guard '/^(thm ZarRecursive$/,/^(/s/mark root depth S budget E r w nat marked guarded/mark root depth S budget E r w nat marked seen/' ZarRecursive
mutate physical-history-recursive-run '/^(thm ZarRecursive$/,/^(/s/source t a i mode fuel F b H c v nodes call/source a t i mode fuel F b H c v nodes call/' ZarRecursive
mutate physical-history-recursive-frame '/^(thm ZarRecursive$/,/^(/s/levels steady initial stride mux headFrame room/levels steady initial stride mux frame room/' ZarRecursive
mutate physical-history-recursive-read '/^(thm ZarRecursive$/,/^(/s/silent (openings table dom)/silent (facts table dom)/' ZarRecursive
mutate physical-history-recursive-end '/^(thm ZarRecursive$/,/^(/s/levels ready nodes locals (facts table dom)/levels ready nodes locals (openings table dom)/' ZarRecursive
mutate physical-history-recursive-mark '/^(thm ZarRecursive$/,/^(/s/head hot mark root depth S budget E r w nat/head mark hot root depth S budget E r w nat/' ZarRecursive
mutate physical-history-recursive-quote '/^(thm ZarRecursive$/,/^(/s/run rank constants qx qt/run rank constants qt qx/' ZarRecursive
mutate type-path-binder-children '/^(thm ZasBinder$/,/^(/s/domain kind fresh opened body kind2/body kind fresh opened domain kind2/' ZasBinder
mutate type-path-binder-domain '/^(thm ZasBinder$/,/^(/s/ty A j B l level x C m a read/ty A j B l level y C m a read/' ZasBinder
mutate type-path-binder-entry '/^(thm ZasBinder$/,/^(/s/read create kind atU fresh/read create kind atT fresh/' ZasBinder
mutate type-path-binder-body '/^(thm ZasBinder$/,/^(/s/read t F b G q level2 kind2 atT/read t F b G q level2 kind atT/' ZasBinder
mutate type-path-binder-site '/^(thm ZasBinder$/,/^(/s/read t F b G q level2 kind2 atT/read t F b G q level2 kind2 atU/' ZasBinder
mutate type-path-binder-selection '/^(thm ZasBinder$/,/^(/s/node level level2 G q H c v ready/node level2 level G q H c v ready/' ZasBinder
mutate type-path-binder-node '/^(thm ZasBinder$/,/^(/s/v ready nodes picked/v ready ready picked/' ZasBinder
mutate type-path-binder-trail '/^(thm ZasBinder$/,/^(/s/ZarPrep view lo G H trail/ZarPrep view lo F H trail/' ZasBinder
mutate type-path-binder-join '/^(thm ZasBinder$/,/^(/s/(view G) (view H) fg gh/(view G) (view H) gh fg/' ZasBinder
mutate type-path-binder-preparation '/^(thm ZasBinder$/,/^(/s/mx ac mz fh/mx ac mz fg/' ZasBinder
mutate type-path-binder-marks '/^(thm ZasBinder$/,/^(/s/mx ac mz fh/mz ac mx fh/' ZasBinder
mutate type-path-binder-syntax '/^(thm ZasBinder$/,/^(/s/atU atT liveRoot st syntax/atU atT st liveRoot syntax/' ZasBinder
mutate type-path-binding-slot '/^(thm ZasBinding$/,/^(/s/let i (FxFive (idx t))/let i (FsSix (idx t))/' ZasBinding
mutate type-path-binding-order '/^(thm ZasBinding$/,/^(/s/replace rec t d x y S mid G n v run goal/replace rec t d y x S mid G n v run goal/' ZasBinding
mutate type-path-binding-store '/^(thm ZasBinding$/,/^(/s/CxPut pick L (addr L i) w/CxPut pick L (addr H i) w/' ZasBinding
mutate type-path-binding-exit '/^(thm ZasBinding$/,/^(/s/data H j z L m w opened/data H j z H m w opened/' ZasBinding
mutate type-path-binding-depth '/^(thm ZasBinding$/,/^(/s/inside z (BiS d) H j L m w child/inside z d H j L m w child/' ZasBinding
mutate type-path-binding-root '/^(thm ZasBinding$/,/^(/s/ZasResume view lo idx addr len pick t S H L/ZasResume view lo idx addr len pick z S H L/' ZasBinding
mutate type-path-binding-open '/^(thm ZasBinding$/,/^(/s/effect y x BiZ BiZ/effect x y BiZ BiZ/' ZasBinding
mutate type-path-binding-cost '/^(thm ZasBinding$/,/^(/s/HmHeadLimit S mid H j z opened/HmHeadLimit S j H mid z opened/' ZasBinding
mutate type-path-binding-child '/^(thm ZasBinding$/,/^(/s/below z (BiS d) H j L m w child/below z (BiS d) S j L m w child/' ZasBinding
mutate type-path-binding-seen '/^(thm ZasBinding$/,/^(/s/after ready marked/after seen marked/' ZasBinding
mutate type-path-application-order '/^(thm ZasApplication$/,/^(/s/replace rec t d x y S mid G n v run goal/replace rec t d y x S mid G n v run goal/' ZasApplication
mutate type-path-application-function '/^(thm ZasApplication$/,/^(/s/inside x (BiS d) S mid F k f first/inside y (BiS d) S mid F k f first/' ZasApplication
mutate type-path-application-child '/^(thm ZasApplication$/,/^(/s/inside z (BiS d) H j L m w child/inside z (BiS d) F j L m w child/' ZasApplication
mutate type-path-application-depth '/^(thm ZasApplication$/,/^(/s/below x (BiS d) S mid F k f first/below x d S mid F k f first/' ZasApplication
mutate type-path-application-input '/^(thm ZasApplication$/,/^(/s/before funSeen funMark goal/before seen funMark goal/' ZasApplication
mutate type-path-application-join '/^(thm ZasApplication$/,/^(/s/ZakJoin (view S) (view F) (view H)/ZakJoin (view S) (view H) (view F)/' ZasApplication
mutate type-path-application-body '/^(thm ZasApplication$/,/^(/s/effect (XzArg idx addr F f)/effect (XzFun idx addr F f)/' ZasApplication
mutate type-path-application-open '/^(thm ZasApplication$/,/^(/s/HmHeadLimit F k H j z opened/HmHeadLimit S k H j z opened/' ZasApplication
mutate type-path-application-result '/^(thm ZasApplication$/,/^(/s/below z (BiS d) H j L m w child/below z (BiS d) H j L m w first/' ZasApplication
mutate type-path-application-publish '/^(thm ZasApplication$/,/^(/s/ZasResume view lo idx addr len pick t S H L m w/ZasResume view lo idx addr len pick t S H L m f/' ZasApplication
mutate type-path-run-recursion '/^(thm ZasRun$/,/^(/s/ZaoLift step rec inside/ZaoLift step rec below/' ZasRun
mutate type-path-run-slot '/^(thm ZasRun$/,/^(/s/let i (FxFive (idx t))/let i (FsSix (idx t))/' ZasRun
mutate type-path-run-binding '/^(thm ZasRun$/,/^(/s/let bind (McWordEq k (word Pk11))/let bind (McWordEq k (word Pk10))/' ZasRun
mutate type-path-run-application '/^(thm ZasRun$/,/^(/s/let app (McWordEq k (word Pk10))/let app (McWordEq k (word Pk11))/' ZasRun
mutate type-path-run-cost '/^(thm ZasRun$/,/^(/s/ZasHit view lo idx addr len t S G n v mid/ZasHit view lo idx addr len t S G n v b/' ZasRun
mutate type-path-run-witness '/^(thm ZasRun$/,/^(/s/before seen marked call paid zero/before seen marked run paid zero/' ZasRun
mutate type-path-run-alternative '/^(thm ZasRun$/,/^(/s/CxCase bind body alt S mid ok branch/CxCase bind alt body S mid ok branch/' ZasRun
mutate type-path-run-induction '/^(thm ZasRun$/,/^(/s/effect write inside below seen nat/effect write below inside seen nat/' ZasRun
mutate type-path-run-tag '/^(thm ZasRun$/,/^(/s/application skip isApp/application isApp skip/' ZasRun
mutate type-path-run-store '/^(thm ZasRun$/,/^(/s/ZasStore inj sep view lo idx addr len max pick t S mid G n t v/ZasStore inj sep view lo idx addr len max pick t S mid G n v v/' ZasRun
mutate type-path-change-head '/^(thm ZasChange$/,/^(/s/heads H t v ready/heads H v t ready/' ZasChange
mutate type-path-change-type '/^(thm ZasChange$/,/^(/s/types H t v ready/types H t t ready/' ZasChange
mutate type-path-change-post '/^(thm ZasChange$/,/^(/s/ZasHead (view H) (view A)/ZasHead (view H) (view B)/' ZasChange
mutate type-path-change-write '/^(thm ZasChange$/,/^(/s/ZasType (view H) (view B)/ZasType (view H) (view A)/' ZasChange
mutate type-path-change-value '/^(thm ZasChange$/,/^(/s/edit value prior/edit prior value/' ZasChange
mutate type-path-change-budget '/^(thm ZasChange$/,/^(/s/max a v H b exit write/max a v H c exit write/' ZasChange
mutate type-path-change-tail '/^(thm ZasChange$/,/^(/s/pick t v H b exit tail/pick v t H b exit tail/' ZasChange
mutate type-path-change-raw '/^(thm ZasChange$/,/^(/s/write goal store/write goal prior/' ZasChange
mutate type-path-reads-index '/^(thm ZasReads$/,/^(/s/ZasSort inj sep view lo lo tree head hot/ZasSort inj sep view lo lo tree hot head/' ZasReads
mutate type-path-reads-heap '/^(thm ZasReads$/,/^(/s/t A j B l u post kind data/t B j A l u post kind data/' ZasReads
mutate type-path-reads-guard '/^(thm ZasReads$/,/^(/s/post kind data ready/post data kind ready/' ZasReads
mutate type-path-reads-operand '/^(thm ZasReads$/,/^(/s/A t) tail rest/A t) tail data/' ZasReads
mutate type-path-dispatch-arm '/^(thm ZasDispatch$/,/^(/s/start after seen marked run/after start seen marked run/' ZasDispatch
mutate type-path-dispatch-products '/^(thm ZasDispatch$/,/^(/s/products no skip tag act/products skip no tag act/' ZasDispatch
mutate type-path-dispatch-bind '/^(thm ZasDispatch$/,/^(/s/binders no skip other act/binders skip no other act/' ZasDispatch
mutate type-path-dispatch-cut '/^(thm ZasDispatch$/,/^(/s/ready nodes read create/ready nodes create read/' ZasDispatch
mutate type-path-dispatch-constructor '/^(thm ZasDispatch$/,/^(/s/levels root depth S mid E r w read create/levels root depth S mid E r w read read/' ZasDispatch
mutate type-path-recursive-column '/^(thm ZasRecursive$/,/^(/s/stride mux headFrame room/stride mux headFrame rooms/' ZasRecursive
mutate type-path-recursive-types '/^(thm ZasRecursive$/,/^(/s/view lo pick) rooms))/view lo pick) room))/' ZasRecursive
mutate type-path-recursive-source '/^(thm ZasRecursive$/,/^(/s/actual target local paired sim plain/actual source local paired sim plain/' ZasRecursive
mutate type-path-recursive-counter '/^(thm ZasRecursive$/,/^(/s/origin big ticks nodes/origin big quiet nodes/' ZasRecursive
mutate type-path-recursive-key '/^(thm ZasRecursive$/,/^(/s/view lo pick H t v/view lo pick H v t/' ZasRecursive
mutate type-path-recursive-table '/^(thm ZasRecursive$/,/^(/s/empty blank boot write types ticks physical/empty blank boot types write ticks physical/' ZasRecursive
mutate type-path-recursive-history '/^(thm ZasRecursive$/,/^(/s/types ticks physical/types ticks plain/' ZasRecursive
mutate type-path-recursive-open '/^(thm ZasRecursive$/,/^(/s/source t a i mode fuel F b H c v nodes call/source a t i mode fuel F b H c v nodes call/' ZasRecursive
mutate type-path-recursive-head '/^(thm ZasRecursive$/,/^(/s/effect write access index (openings table dom)/effect write access index (facts table dom)/' ZasRecursive
mutate type-path-recursive-mark '/^(thm ZasRecursive$/,/^(/s/head hot word idx addr len max p atoms levels post/head mark word idx addr len max p atoms levels post/' ZasRecursive
mutate type-path-recursive-site '/^(thm ZasRecursive$/,/^(/s/nodes read create (facts table dom)/nodes read create (openings table dom)/' ZasRecursive
mutate type-path-recursive-fields '/^(thm ZasRecursive$/,/^(/s/clear parsed openings fields marked/clear parsed openings facts marked/' ZasRecursive
mutate type-path-recursive-input '/^(thm ZasRecursive$/,/^(/s/quiet start finish seen nat/quiet finish start seen nat/' ZasRecursive
mutate type-path-recursive-quote '/^(thm ZasRecursive$/,/^(/s/marked run rank constants qx qt/marked run rank constants qt qx/' ZasRecursive
mutate row-path-start-heap '/^(thm ZatStart$/,/^(/s/left (lo A) (And/left (lo B) (And/' ZatStart
mutate row-path-start-head '/^(thm ZatStart$/,/^(/s/head ty BiZ A j B l u/head ty BiZ A l B j u/' ZatStart
mutate row-path-start-atoms '/^(thm ZatStart$/,/^(/s/p atoms levels B)/p atoms levels A)/' ZatStart
mutate row-path-choice-order '/^(thm ZatChoice$/,/^(/s/ZalTest (idx u) (idx v)/ZalTest (idx v) (idx u)/' ZatChoice
mutate row-path-choice-greater '/^(thm ZatChoice$/,/^(/s/yes test (finish u)/yes test (finish v)/' ZatChoice
mutate row-path-choice-other '/^(thm ZatChoice$/,/^(/s/no (Not test) (finish v)/no (Not test) (finish u)/' ZatChoice
mutate row-path-choice-tag '/^(thm ZatChoice$/,/^(/s/returned (word HxSort) m/returned (word Pk8) m/' ZatChoice
mutate row-path-choice-input '/^(thm ZatChoice$/,/^(/s/done (make m G q) made/done (make m H q) made/' ZatChoice
mutate row-path-choice-result '/^(thm ZatChoice$/,/^(/s/G q H c w (done/G q H c z (done/' ZatChoice
mutate row-path-binder-domain '/^(thm ZatBinder$/,/^(/s/safe ty A j B l level atU/safe ty B j B l level atU/' ZatBinder
mutate row-path-binder-body '/^(thm ZatBinder$/,/^(/s/safe t F b G q level2 atT/safe t F b G q level atT/' ZatBinder
mutate row-path-binder-marks '/^(thm ZatBinder$/,/^(/s/sx sz mx mz codeU codeV/sx sz mz mx codeU codeV/' ZatBinder
mutate row-path-binder-choice '/^(thm ZatBinder$/,/^(/s/ZatChoice view word idx node level level2/ZatChoice view word idx node level2 level/' ZatBinder
mutate row-path-binder-exit '/^(thm ZatBinder$/,/^(/s/G q H c v returned picked/G q E c v returned picked/' ZatBinder
mutate row-path-binder-value '/^(thm ZatBinder$/,/^(/s/G q H c v returned picked/G q H c w returned picked/' ZatBinder
mutate row-path-dispatch-entry '/^(thm ZatDispatch$/,/^(/s/start after seen marked run/after start seen marked run/' ZatDispatch
mutate row-path-dispatch-raise '/^(thm ZatDispatch$/,/^(/s/root x S mid E r w ready nodes returned/root y S mid E r w ready nodes returned/' ZatDispatch
mutate row-path-dispatch-return '/^(thm ZatDispatch$/,/^(/s/ready nodes returned (sorts tag raised)/ready returned nodes (sorts tag raised)/' ZatDispatch
mutate row-path-dispatch-branch '/^(thm ZatDispatch$/,/^(/s/products no skip tag act/products skip no tag act/' ZatDispatch
mutate row-path-dispatch-binders '/^(thm ZatDispatch$/,/^(/s/binders no skip other act/binders skip no other act/' ZatDispatch
mutate row-path-dispatch-pi '/^(thm ZatDispatch$/,/^(/s/ZatBinder view lo tree word idx addr len max pick slot node infer head/ZatBinder view lo tree word idx addr len max pick slot node head infer/' ZatDispatch
mutate row-path-dispatch-lambda '/^(thm ZatDispatch$/,/^(/s/ZatLambda view lo tree word idx addr len max pick slot node infer head/ZatLambda view lo tree word idx addr len max pick slot node head infer/' ZatDispatch
mutate row-path-recursive-frame '/^(thm ZatRecursive$/,/^(/s/actual target local paired sim guard/actual target local paired sim plain/' ZatRecursive
mutate row-path-recursive-row '/^(thm ZatRecursive$/,/^(/s/nodes returned safe (facts table dom)/nodes physical safe (facts table dom)/' ZatRecursive
mutate row-path-recursive-site '/^(thm ZatRecursive$/,/^(/s/ZatStart view lo tree head hot/ZatStart view lo tree head mark/' ZatRecursive
mutate row-path-recursive-arity '/^(thm ZatRecursive$/,/^(/s/ZatPermit inj sep split/ZatPermit inj sep keys/' ZatRecursive
mutate row-path-recursive-initial '/^(thm ZatRecursive$/,/^(/s/key view slot origin hot mark/key view slot origin mark hot/' ZatRecursive
mutate row-path-recursive-facts '/^(thm ZatRecursive$/,/^(/s/safe (facts table dom)/safe (openings table dom)/' ZatRecursive
mutate row-path-recursive-constructor '/^(thm ZatRecursive$/,/^(/s/actual closed physical/actual closed guard/' ZatRecursive
mutate row-path-recursive-domains '/^(thm ZatRecursive$/,/^(/s/clear parsed openings fields marked/clear parsed openings facts marked/' ZatRecursive
mutate row-path-recursive-histories '/^(thm ZatRecursive$/,/^(/s/quiet start finish seen nat/quiet finish start seen nat/' ZatRecursive
mutate row-path-recursive-quote '/^(thm ZatRecursive$/,/^(/s/marked run rank constants qx qt/marked run rank constants qt qx/' ZatRecursive
mutate growth-path-dispatch-mark '/^(thm ZauDispatch$/,/^(/s/tagged info/run info/' ZauDispatch
mutate growth-path-dispatch-key '/^(thm ZauDispatch$/,/^(/s/levels back cases/levels cases back/' ZauDispatch
mutate growth-path-dispatch-run '/^(thm ZauDispatch$/,/^(/s/start after seen marked run/after start seen marked run/' ZauDispatch
mutate growth-path-dispatch-skip '/^(thm ZauDispatch$/,/^(/s/run absent cost nat/run absent nat cost/' ZauDispatch
mutate growth-path-dispatch-next '/^(thm ZauDispatch$/,/^(/s/grow (BiS depth) (BiNext BiZ depth nat)/grow depth nat/' ZauDispatch
mutate growth-path-dispatch-child '/^(thm ZauDispatch$/,/^(/s/absent cost nat/absent cost marked/' ZauDispatch
mutate growth-path-recursive-head '/^(thm ZauRecursive$/,/^(/s/effect write access index (openings table dom)/effect write access index (facts table dom)/' ZauRecursive
mutate growth-path-recursive-start '/^(thm ZauRecursive$/,/^(/s/ready nodes returned safe read create types/ready nodes returned safe create read types/' ZauRecursive
mutate growth-path-recursive-seen '/^(thm ZauRecursive$/,/^(/s/nodes returned safe read create types/nodes physical safe read create types/' ZauRecursive
mutate growth-path-recursive-local '/^(thm ZauRecursive$/,/^(/s/empty blank boot write types ticks physical/empty blank boot write types ticks returned/' ZauRecursive
mutate growth-path-recursive-fields '/^(thm ZauRecursive$/,/^(/s/parsed openings fields/parsed openings facts/' ZauRecursive
mutate growth-path-recursive-mark '/^(thm ZauRecursive$/,/^(/s/origin hot (ZauMark mark)/origin mark (ZauMark hot)/' ZauRecursive
mutate growth-path-recursive-layer '/^(thm ZauRecursive$/,/^(/s/levels back layer/levels bound layer/' ZauRecursive
mutate growth-path-recursive-depth '/^(thm ZauRecursive$/,/^(/s/r w) nat marked/r w) marked nat/' ZauRecursive
mutate growth-path-recursive-budget '/^(thm ZauRecursive$/,/^(/s/S budget E r w) nat marked/S r E budget w) nat marked/' ZauRecursive
mutate growth-path-recursive-history '/^(thm ZauRecursive$/,/^(/s/stable quiet start finish seen nat/stable quiet finish start seen nat/' ZauRecursive
mutate growth-path-recursive-quote '/^(thm ZauRecursive$/,/^(/s/run rank constants qx qt/run rank constants qt qx/' ZauRecursive
mutate growth-path-before-reverse '/^(thm ZauBefore$/,/^(/s/ZakPrior X Y prep/ZakPrior Y X prep/' ZauBefore
mutate growth-path-before-prefix '/^(thm ZauBefore$/,/^(/s/left (McPrefix X Y)/left (McPrefix X X)/' ZauBefore
mutate growth-path-before-column '/^(thm ZauBefore$/,/^(/s/McPointer McTypeAt Y x y/McPointer McHeadAt Y x y/' ZauBefore
mutate growth-path-before-handle '/^(thm ZauBefore$/,/^(/s/McPointer McTypeAt X x y/McPointer McTypeAt X y x/' ZauBefore
mutate growth-path-body-domain '/^(thm ZauBody$/,/^(/s/ih x S mid A j ty start/ih x S j A mid ty start/' ZauBody
mutate growth-path-body-site '/^(thm ZauBody$/,/^(/s/safe ty A j B l level atU/safe ty B j A l level atU/' ZauBody
mutate growth-path-body-serial '/^(thm ZauBody$/,/^(/s/create (word Pk3) x B l C m a fresh/create (word Pk2) x B l C m a fresh/' ZauBody
mutate growth-path-body-open '/^(thm ZauBody$/,/^(/s/node y a C m N n z nodes opened/node a y C m N n z nodes opened/' ZauBody
mutate growth-path-body-entry '/^(thm ZauBody$/,/^(/s/ZarMove view lo C N cn okC/ZarMove view lo C N cn okB/' ZauBody
mutate growth-path-body-mark '/^(thm ZauBody$/,/^(/s/okN okF sz mz body/okN okF sz mx body/' ZauBody
mutate growth-path-body-chain '/^(thm ZauBody$/,/^(/s/ZakJoin (view A) (view C) (view N) ac/ZakJoin (view A) (view B) (view N) ac/' ZauBody
mutate growth-path-body-exit '/^(thm ZauBody$/,/^(/s/McPrefixes (view A) (view N) (view F)/McPrefixes (view A) (view C) (view F)/' ZauBody
mutate growth-path-finish-preserve '/^(thm ZauFinish$/,/^(/s/McPrefixes X (view F) Y prefix/McPrefixes X (view S) Y prefix/' ZauFinish
mutate growth-path-finish-live '/^(thm ZauFinish$/,/^(/s/McKeep X Y path root live/McKeep X Y path v live/' ZauFinish
mutate growth-path-finish-row '/^(thm ZauFinish$/,/^(/s/RwBack (McRow Y root) (McRow X root)/RwBack (McRow X root) (McRow Y root)/' ZauFinish
mutate growth-path-finish-target '/^(thm ZauFinish$/,/^(/s/ZauSave inj sep view lo idx addr len max pick root v H c E r w/ZauSave inj sep view lo idx addr len max pick v root H c E r w/' ZauFinish
mutate growth-path-finish-budget '/^(thm ZauFinish$/,/^(/s/ZauSave inj sep view lo idx addr len max pick root v H c E r w/ZauSave inj sep view lo idx addr len max pick root v H r E c w/' ZauFinish
mutate growth-path-finish-source '/^(thm ZauFinish$/,/^(/s/writes prior source st save/writes prior seen st save/' ZauFinish
mutate growth-path-finish-value '/^(thm ZauFinish$/,/^(/s/writes prior source st save/writes prior st source save/' ZauFinish
mutate growth-path-step-debit '/^(thm ZauStep$/,/^(/s/facts root depth S budget E r w mid/facts root depth S mid E r w budget/' ZauStep
mutate growth-path-step-safety '/^(thm ZauStep$/,/^(/s/mid start after seen marked run absent cost result/mid after start seen marked run absent cost result/' ZauStep
mutate growth-path-step-pi '/^(thm ZauStep$/,/^(/s/products no skip tag act/products skip no tag act/' ZauStep
mutate growth-path-step-lambda '/^(thm ZauStep$/,/^(/s/binders no skip other act/binders no other skip act/' ZauStep
mutate growth-path-step-fields '/^(thm ZauStep$/,/^(/s/root depth k x y S mid E r w actual grew/root depth k y x S mid E r w actual grew/' ZauStep
mutate growth-path-step-sort '/^(thm ZauStep$/,/^(/s/ZauSort inj sep view lo word idx addr len max pick node root x/ZauSort inj sep view lo word idx addr len max pick node root y/' ZauStep
mutate growth-path-step-local '/^(thm ZauStep$/,/^(/s/variables no tag act/variables tag no act/' ZauStep
mutate growth-path-step-prefix '/^(thm ZauStep$/,/^(/s/left grew fields (pi no skip tag act)/right grew fields (pi no skip tag act)/' ZauStep
mutate growth-path-step-links '/^(thm ZauStep$/,/^(/s/right grew links (lam no skip other act)/left grew links (lam no skip other act)/' ZauStep
mutate growth-path-step-data '/^(thm ZauStep$/,/^(/s/give sorts variables/give variables sorts/' ZauStep
mutate growth-path-grow-mark '/^(thm ZauGrow$/,/^(/s/let property (ZauAt view lo mark infer)/let property (ZauAt view lo infer mark)/' ZauGrow
mutate growth-path-grow-memo '/^(thm ZauGrow$/,/^(/s/let memo (ZafMemo idx addr S root)/let memo (ZafMemo idx addr E root)/' ZauGrow
mutate growth-path-grow-empty '/^(thm ZauGrow$/,/^(/s/ZeDecision split word idx memo McZero/ZeDecision split word idx memo root/' ZauGrow
mutate growth-path-grow-miss '/^(thm ZauGrow$/,/^(/s/ZafMiss inj sep idx addr len max arm root depth S budget E r w/ZafMiss inj sep idx addr len max arm root depth S r E budget w/' ZauGrow
mutate growth-path-grow-depth '/^(thm ZauGrow$/,/^(/s/ZakDepth inj sep idx addr len max arm root depth/ZakDepth inj sep idx addr len max arm root (BiS depth)/' ZauGrow
mutate growth-path-grow-debit '/^(thm ZauGrow$/,/^(/s/cases root depth S budget E r w mid/cases root depth S budget E r w budget/' ZauGrow
mutate growth-path-grow-start '/^(thm ZauGrow$/,/^(/s/mid start after seen marked run/mid after start seen marked run/' ZauGrow
mutate growth-path-grow-branch '/^(thm ZauGrow$/,/^(/s/left (-> (arm root depth k x y S mid E r w) goal)/left (-> (arm root depth k x y S budget E r w) goal)/' ZauGrow
mutate growth-path-grow-recursion '/^(thm ZauGrow$/,/^(/s/run absent cost nat ih/run absent cost nat descend/' ZauGrow
mutate growth-path-grow-hit '/^(thm ZauGrow$/,/^(/s/ZakIdentity inj sep view idx addr len max arm root depth S budget E r w/ZakIdentity inj sep view idx addr len max arm root depth E budget S r w/' ZauGrow
mutate growth-path-lambda-case '/^(thm ZauLambda$/,/^(/s/root depth x y k S mid E r w arm/root depth y x k S mid E r w arm/' ZauLambda
mutate growth-path-lambda-depth '/^(thm ZauLambda$/,/^(/s/deeper (BiNext BiZ depth nat)/deeper nat/' ZauLambda
mutate growth-path-lambda-entry '/^(thm ZauLambda$/,/^(/s/nodes safe read create ih start okF/nodes safe read create ih okF start/' ZauLambda
mutate growth-path-lambda-children '/^(thm ZauLambda$/,/^(/s/okF sx sz mx mz atU domain/okF sx sz mz mx atU domain/' ZauLambda
mutate growth-path-lambda-close '/^(thm ZauLambda$/,/^(/s/len node x t a F b H c v nodes close/len node x t a F b S c v nodes close/' ZauLambda
mutate growth-path-lambda-result '/^(thm ZauLambda$/,/^(/s/pick root v S F H c E r w/pick root w S F H c E r w/' ZauLambda
mutate growth-path-lambda-heap '/^(thm ZauLambda$/,/^(/s/writes seen prefix prep/writes seen prep prefix/' ZauLambda
mutate growth-path-lambda-product '/^(thm ZauLambda$/,/^(/s/ready (word Pk8) x u J q H c v product/ready (word Pk8) x t J q H c v product/' ZauLambda
mutate growth-path-lambda-returned '/^(thm ZauLambda$/,/^(/s/returned (word Pk8) x u J q H c v product/returned (word Pk8) x u F q H c v product/' ZauLambda
mutate growth-path-lambda-root '/^(thm ZauLambda$/,/^(/s/atU src syntax/atU seen syntax/' ZauLambda
mutate growth-path-lambda-left '/^(thm ZauLambda$/,/^(/s/left grow (detail A j ty B l level C a N n z F b t H v)/left grow (detail A j ty B l level C a N n z F b t E v)/' ZauLambda
mutate growth-path-lambda-right '/^(thm ZauLambda$/,/^(/s/right grow (detail A j ty B l level C a N n z F b t H v)/right grow (detail A j ty B l level C a N n z F b t H w)/' ZauLambda
mutate growth-path-save-heap '/^(thm ZauSave$/,/^(/s/t v H H b E c w/t v H E b E c w/' ZauSave
mutate growth-path-save-budget '/^(thm ZauSave$/,/^(/s/t v H H b E c w/t v H H c E b w/' ZauSave
mutate growth-path-save-active '/^(thm ZauSave$/,/^(/s/McRow (view H) v)) value/McRow (view H) v)) source/' ZauSave
mutate growth-path-save-root '/^(thm ZauSave$/,/^(/s/writes H t v start seen live/writes H v t start seen live/' ZauSave
mutate growth-path-save-prefix '/^(thm ZauSave$/,/^(/s/source (PnIdentity (view H))/source (PnIdentity (view E))/' ZauSave
mutate growth-path-leaf-word '/^(thm ZauLeaf$/,/^(/s/McWordEq k (word If12)/McWordEq k (word Pk3)/' ZauLeaf
mutate growth-path-leaf-operand '/^(thm ZauLeaf$/,/^(/s/max (idx t) y)/max (idx t) x)/' ZauLeaf
mutate growth-path-leaf-target '/^(thm ZauLeaf$/,/^(/s/pick t y S mid E r w writes/pick t x S mid E r w writes/' ZauLeaf
mutate growth-path-leaf-budget '/^(thm ZauLeaf$/,/^(/s/S mid (CxExit E r w) arm/S r (CxExit E mid w) arm/' ZauLeaf
mutate growth-path-leaf-order '/^(thm ZauLeaf$/,/^(/s/writes start seen active/writes start active seen/' ZauLeaf
mutate growth-path-sort-increment '/^(thm ZauSort$/,/^(/s/let next (word (BiS (idx x)))/let next (word (idx x))/' ZauSort
mutate growth-path-sort-node '/^(thm ZauSort$/,/^(/s/nodes tag next zero S mid H c v/nodes tag zero next S mid H c v/' ZauSort
mutate growth-path-sort-prefix '/^(thm ZauSort$/,/^(/s/ZakPrior (view S) (view H) prep/ZakPrior (view H) (view S) prep/' ZauSort
mutate growth-path-sort-save '/^(thm ZauSort$/,/^(/s/pick root v H c E r w writes/pick root v S mid E r w writes/' ZauSort
mutate growth-path-sort-seen '/^(thm ZauSort$/,/^(/s/ZasCarry view S H root prep seen/ZasCarry view S H v prep seen/' ZauSort
mutate growth-path-sort-value '/^(thm ZauSort$/,/^(/s/returned tag next zero S mid H c v/returned tag next zero S mid H c w/' ZauSort
mutate growth-path-binder-depth '/^(thm ZauBinder$/,/^(/s/let d (BiS depth)/let d depth/' ZauBinder
mutate growth-path-binder-domain '/^(thm ZauBinder$/,/^(/s/depth x y S mid A j ty B l level C m a N n z F b t nodes/depth y x S mid A j ty B l level C m a N n z F b t nodes/' ZauBinder
mutate growth-path-binder-site '/^(thm ZauBinder$/,/^(/s/safe t F b G q level2 atT/safe ty A j B l level atU/' ZauBinder
mutate growth-path-binder-marks '/^(thm ZauBinder$/,/^(/s/sx sz mx mz atU domain kind fresh opened body/sx sz mz mx atU domain kind fresh opened body/' ZauBinder
mutate growth-path-binder-children '/^(thm ZauBinder$/,/^(/s/atU domain kind fresh opened body/atU body kind fresh opened domain/' ZauBinder
mutate growth-path-binder-sort '/^(thm ZauBinder$/,/^(/s/read t F b G q level2 kind2 atT/read t F b G q level kind2 atT/' ZauBinder
mutate growth-path-binder-choice '/^(thm ZauBinder$/,/^(/s/ZarChoice view lo word idx node level level2/ZarChoice view lo word idx node level2 level/' ZauBinder
mutate growth-path-binder-join '/^(thm ZauBinder$/,/^(/s/ZakJoin (view F) (view G) (view H) fg/ZakJoin (view F) (view H) (view G) fg/' ZauBinder
mutate growth-path-binder-node '/^(thm ZauBinder$/,/^(/s/G q H c v returned picked/G q H c root returned picked/' ZauBinder
mutate growth-path-binder-save '/^(thm ZauBinder$/,/^(/s/pick root v S F H c E r w/pick v root S F H c E r w/' ZauBinder
mutate growth-path-binder-visible '/^(thm ZauBinder$/,/^(/s/codeU codeV atU atT visible syntax/codeU codeV atU atT st syntax/' ZauBinder
mutate growth-path-binder-first '/^(thm ZauBinder$/,/^(/s/(mark x d S mid A j ty) next mx/(mark x d S mid A j ty) next mz/' ZauBinder
mutate growth-path-binder-second '/^(thm ZauBinder$/,/^(/s/(mark z d N n F b t) next mz/(mark z d N n F b t) nat mz/' ZauBinder
mutate growth-path-binder-sequence '/^(thm ZauBinder$/,/^(/s/root depth x y k S mid E r w arm/root depth x y k S r E mid w arm/' ZauBinder
mutate growth-path-binder-prefix '/^(thm ZauBinder$/,/^(/s/left prefix (Pi P Prop/right prefix (Pi P Prop/' ZauBinder
mutate growth-path-binder-links '/^(thm ZauBinder$/,/^(/s/right prefix (Pi P Prop/left prefix (Pi P Prop/' ZauBinder
mutate operand-path-back-guard '/^(thm ZavBack$/,/^(/s/(before first)/(before last)/' ZavBack
mutate operand-path-back-motive '/^(thm ZavBack$/,/^(/s/(-> (lo X) (lo F))/(-> (lo X) (lo H))/' ZavBack
mutate operand-path-back-edit '/^(thm ZavBack$/,/^(/s/(McEdit (view I) (view J)/(McEdit (view J) (view I)/' ZavBack
mutate operand-path-back-entry '/^(thm ZavBack$/,/^(/s/(fn okF (lo F) okF)/(fn okF (lo H) okF)/' ZavBack
mutate operand-path-exit-reverse '/^(thm ZavExit$/,/^(/s/(ZavBack view lo F H/(ZavBack view lo H F/' ZavExit
mutate operand-path-exit-local '/^(thm ZavExit$/,/^(/s/len node x t a F b H c v nodes close/len node x a t F b H c v nodes close/' ZavExit
mutate operand-path-exit-fuel '/^(thm ZavExit$/,/^(/s/BiZ Pk1 HmHeadLimit F b J q u/BiZ Pk1 HmHeadLimit F q J b u/' ZavExit
mutate operand-path-exit-domain '/^(thm ZavExit$/,/^(/s/(ready (word Pk8) x u/(ready (word Pk8) u x/' ZavExit
mutate operand-path-exit-tag '/^(thm ZavExit$/,/^(/s/(ready (word Pk8)/(ready (word Pk9)/' ZavExit
mutate operand-path-bounds-pair '/^(thm ZavBounds$/,/^(/s/first last/last first/' ZavBounds
mutate operand-path-bounds-array '/^(thm ZavBounds$/,/^(/s/(addr S) (len S) max j/(addr E) (len S) max j/' ZavBounds
mutate operand-path-bounds-step '/^(thm ZavBounds$/,/^(/s/(XzTag idx addr S root)/(XzFun idx addr S root)/' ZavBounds
mutate operand-path-bounds-guard '/^(thm ZavBounds$/,/^(/s/(let i (FgThird j)/(let i (FsSix j)/' ZavBounds
mutate operand-path-bounds-charge '/^(thm ZavBounds$/,/^(/s/step S mid ok/step S budget ok/' ZavBounds
mutate operand-path-pi-tag '/^(thm ZavPi$/,/^(/s/tag (McWordEq k (word Pk8))/tag (McWordEq k (word Pk9))/' ZavPi
mutate operand-path-pi-case '/^(thm ZavPi$/,/^(/s/left (no Pk8)/left (no Pk9)/' ZavPi
mutate operand-path-pi-rest '/^(thm ZavPi$/,/^(/s/(And (no Pk9)/(And (no Pk8)/' ZavPi
mutate operand-path-pi-order '/^(thm ZavPi$/,/^(/s/(McWordEq k (word i))/(McWordEq (word i) k)/' ZavPi
mutate operand-path-lam-tag '/^(thm ZavLam$/,/^(/s/tag (McWordEq k (word Pk9))/tag (McWordEq k (word Pk8))/' ZavLam
mutate operand-path-lam-case '/^(thm ZavLam$/,/^(/s/left (no Pk9)/left (no Pk8)/' ZavLam
mutate operand-path-lam-first '/^(thm ZavLam$/,/^(/s/right (no Pk8)/right (no Pk9)/' ZavLam
mutate operand-path-lam-tail '/^(thm ZavLam$/,/^(/s/(And (no Pk10) (no Pk11))/(And (no Pk11) (no Pk10))/' ZavLam
mutate operand-path-kids-tag '/^(thm ZavKids$/,/^(/s/(let k (XzTag/(let k (XzFun/' ZavKids
mutate operand-path-kids-app '/^(thm ZavKids$/,/^(/s/k (word Pk10) back result/k (word Pk11) back result/' ZavKids
mutate operand-path-kids-binder '/^(thm ZavKids$/,/^(/s/root BiS layout safe/root BiStay layout safe/' ZavKids
mutate operand-path-kids-shift '/^(thm ZavKids$/,/^(/s/(shift other)/(flat other)/' ZavKids
mutate operand-path-kids-handle '/^(thm ZavKids$/,/^(/s/code S root layout safe seen/code S k layout safe seen/' ZavKids
mutate operand-path-fetch-copy '/^(thm ZavFetch$/,/^(/s/memory S G rel/memory G S rel/' ZavFetch
mutate operand-path-fetch-target '/^(thm ZavFetch$/,/^(/s/(FbAt (addr G) G)/(FbAt (addr S) G)/' ZavFetch
mutate operand-path-fetch-tag '/^(thm ZavFetch$/,/^(/s/copy i tag/copy j first/' ZavFetch
mutate operand-path-fetch-arg '/^(thm ZavFetch$/,/^(/s/pull k second sy/pull k second sx/' ZavFetch
mutate operand-path-fetch-row '/^(thm ZavFetch$/,/^(/s/(McBack (U l) (V l)/(McBack (V l) (U l)/' ZavFetch
mutate operand-path-fetch-witness '/^(thm ZavFetch$/,/^(/s/(local S G same)/(local G S same)/' ZavFetch
mutate operand-path-classify-view '/^(thm ZavClassify$/,/^(/s/local S G same/local G S same/' ZavClassify
mutate operand-path-classify-stable '/^(thm ZavClassify$/,/^(/s/all G valid/all G stable/' ZavClassify
mutate operand-path-classify-witness '/^(thm ZavClassify$/,/^(/s/(len G) S G/(len S) S G/' ZavClassify
mutate operand-path-classify-direction '/^(thm ZavClassify$/,/^(/s/(-> (ZfAll X) goal)/(-> goal (ZfAll X))/' ZavClassify
mutate operand-path-right-row '/^(thm ZavRight$/,/^(/s/S root stride frame start live/S x stride frame start live/' ZavRight
mutate operand-path-right-tag '/^(thm ZavRight$/,/^(/s/(key k x y McZero)/(key k y x McZero)/' ZavRight
mutate operand-path-right-shape '/^(thm ZavRight$/,/^(/s/(shape x y /(shape y x /' ZavRight
mutate operand-path-right-live '/^(thm ZavRight$/,/^(/s/(closed root live)/(closed McZero zero)/' ZavRight
mutate operand-path-right-serial '/^(thm ZavRight$/,/^(/s/(McR u) y)/(McR u) x)/' ZavRight
mutate operand-path-local-start '/^(thm ZavLocal$/,/^(/s/shape start source tag/shape start source seen/' ZavLocal
mutate operand-path-local-index '/^(thm ZavLocal$/,/^(/s/(FsSix (idx root))/(FsSix (idx y))/' ZavLocal
mutate operand-path-local-tail '/^(thm ZavLocal$/,/^(/s/pick root y S mid ok save/pick root x S mid ok save/' ZavLocal
mutate operand-path-local-sentinel '/^(thm ZavLocal$/,/^(/s/(nz empty term)/(nz tag term)/' ZavLocal
mutate operand-path-local-row '/^(thm ZavLocal$/,/^(/s/(all y live term/(all root source term/' ZavLocal
mutate operand-path-all-index '/^(thm ZavAll$/,/^(/s/pick count natural law mux separate apart/pick count natural law mux apart separate/' ZavAll
mutate operand-path-all-rooms '/^(thm ZavAll$/,/^(/s/(left (SzRoom/(right (SzRoom/' ZavAll
mutate operand-path-all-slot '/^(thm ZavAll$/,/^(/s/quiet F ready fits/quiet origin ready fits/' ZavAll
mutate operand-path-all-projection '/^(thm ZavAll$/,/^(/s/(project i x y F j G m v call)/(project i y x F j G m v call)/' ZavAll
mutate operand-path-all-origin '/^(thm ZavAll$/,/^(/s/slot bare origin L ptr F boot ready/slot bare F L ptr F boot ready/' ZavAll
mutate operand-path-all-history '/^(thm ZavAll$/,/^(/s/closure kept trace/kept closure trace/' ZavAll
mutate operand-path-all-sentinel '/^(thm ZavAll$/,/^(/s/ZoEmpty count empty zero blank/ZoEmpty count zero empty blank/' ZavAll
mutate operand-path-all-domain '/^(thm ZavAll$/,/^(/s/(right (ZfFlow/(left (ZfFlow/' ZavAll
mutate operand-path-keep-destination '/^(thm ZavKeep$/,/^(/s/let Y (view H)/let Y (view F)/' ZavKeep
mutate operand-path-keep-live '/^(thm ZavKeep$/,/^(/s/McKeep X Y path t live/McKeep Y X path t live/' ZavKeep
mutate operand-path-keep-transfer '/^(thm ZavKeep$/,/^(/s/RwBack (McRow Y t) (McRow X t)/RwBack (McRow X t) (McRow Y t)/' ZavKeep
mutate operand-path-keep-key '/^(thm ZavKeep$/,/^(/s/McKeyKeep X Y path t live/McKeyKeep X Y path McZero live/' ZavKeep
mutate operand-path-open-exit-origin '/^(thm ZavOpenExit$/,/^(/s/ZarTrail view lo F X/ZarTrail view lo G X/' ZavOpenExit
mutate operand-path-open-exit-word '/^(thm ZavOpenExit$/,/^(/s/KzSeen view X v/KzSeen view X u/' ZavOpenExit
mutate operand-path-open-exit-heap '/^(thm ZavOpenExit$/,/^(/s/KzSeen view X v/KzSeen view G v/' ZavOpenExit
mutate operand-path-open-exit-prefix '/^(thm ZavOpenExit$/,/^(/s/pair (ZarTrail view lo F G)/pair (ZarTrail view lo G F)/' ZavOpenExit
mutate operand-path-open-read '/^(thm ZavOpenStep$/,/^(/s/fields h t ready seen tag first second/fields h t ready seen tag second first/' ZavOpenStep
mutate operand-path-open-hit '/^(thm ZavOpenStep$/,/^(/s/done here arg/done here seen/' ZavOpenStep
mutate operand-path-open-skip '/^(thm ZavOpenStep$/,/^(/s/mid t H n z done here seen/mid a H n z done here seen/' ZavOpenStep
mutate operand-path-open-left-debit '/^(thm ZavOpenStep$/,/^(/s/valid x a i close f h mid U/valid x a i close f h b U/' ZavOpenStep
mutate operand-path-open-right-shift '/^(thm ZavOpenStep$/,/^(/s/valid y a (s i) close/valid y a i close/' ZavOpenStep
mutate operand-path-open-right-heap '/^(thm ZavOpenStep$/,/^(/s/close g U r G m v rcall/close g h r G m v rcall/' ZavOpenStep
mutate operand-path-open-right-fuel '/^(thm ZavOpenStep$/,/^(/s/close g U r G m v rcall/close f U r G m v rcall/' ZavOpenStep
mutate operand-path-open-argument '/^(thm ZavOpenStep$/,/^(/s/ZasCarry view h U a/ZasCarry view h U t/' ZavOpenStep
mutate operand-path-open-join '/^(thm ZavOpenStep$/,/^(/s/ZarJoin view lo h U G one two/ZarJoin view lo h U G two one/' ZavOpenStep
mutate operand-path-open-reuse '/^(thm ZavOpenStep$/,/^(/s/ZasCarry view h G t/ZasCarry view h G y/' ZavOpenStep
mutate operand-path-open-allocation '/^(thm ZavOpenStep$/,/^(/s/nodes k u v G m H n z made/nodes k v u G m H n z made/' ZavOpenStep
mutate operand-path-open-result '/^(thm ZavOpenStep$/,/^(/s/returned k u v G m H n z made/returned k u v G m H n u made/' ZavOpenStep
mutate operand-path-open-operands '/^(thm ZavOpen$/,/^(/s/(KzTree step) y a C m/(KzTree step) a y C m/' ZavOpen
mutate operand-path-open-argument-count '/^(thm ZavOpen$/,/^(/s/let k (FgThird (idx a))/let k (FgThird (idx y))/' ZavOpen
mutate operand-path-open-mode '/^(thm ZavOpen$/,/^(/s/valid y a BiZ BiZ HmHeadLimit/valid y a BiZ Pk1 HmHeadLimit/' ZavOpen
mutate operand-path-open-initial-depth '/^(thm ZavOpen$/,/^(/s/valid y a BiZ BiZ HmHeadLimit/valid y a Pk1 BiZ HmHeadLimit/' ZavOpen
mutate operand-path-open-visible '/^(thm ZavOpen$/,/^(/s/call ready sy sa/call ready sa sy/' ZavOpen
mutate operand-path-open-budget '/^(thm ZavOpen$/,/^(/s/ZavOpenExit view lo C G r w N n z/ZavOpenExit view lo C G n w N r z/' ZavOpen
mutate operand-path-fresh-counter '/^(thm ZavFresh$/,/^(/s/(BiS (idx (B slot)))/(BiS (idx (C slot)))/' ZavFresh
mutate operand-path-fresh-node '/^(thm ZavFresh$/,/^(/s/(H slot) x H l C m a call/(H slot) x B l C m a call/' ZavFresh
mutate operand-path-fresh-value '/^(thm ZavFresh$/,/^(/s/(H slot) x H l C m a call/(H slot) a H l C m x call/' ZavFresh
mutate operand-path-fresh-exit '/^(thm ZavFresh$/,/^(/s/C m a fresh (KzSeen view C a)/C m a fresh (KzSeen view B a)/' ZavFresh
mutate operand-path-body-call '/^(thm ZavBody$/,/^(/s/ih x S mid A j ty/ih y S mid A j ty/' ZavBody
mutate operand-path-body-guard '/^(thm ZavBody$/,/^(/s/safe ty A j B l level atU/safe ty B j A l level atU/' ZavBody
mutate operand-path-body-mark '/^(thm ZavBody$/,/^(/s/sx mx domain/sy mx domain/' ZavBody
mutate operand-path-body-sort '/^(thm ZavBody$/,/^(/s/read create kind atU fresh/read create fresh atU kind/' ZavBody
mutate operand-path-body-target '/^(thm ZavBody$/,/^(/s/ZasCarry view A C y/ZasCarry view A C x/' ZavBody
mutate operand-path-body-path '/^(thm ZavBody$/,/^(/s/ZavKeep view S A y sa sy/ZavKeep view A S y sa sy/' ZavBody
mutate operand-path-body-create '/^(thm ZavBody$/,/^(/s/B l C m a returned fresh/C l B m a returned fresh/' ZavBody
mutate operand-path-body-entry '/^(thm ZavBody$/,/^(/s/(word Pk3) x B l C m a ready fresh/(word Pk3) y B l C m a ready fresh/' ZavBody
mutate operand-path-body-open '/^(thm ZavBody$/,/^(/s/max node y a C m N n z/max node a y C m N n z/' ZavBody
mutate operand-path-pi-operands '/^(thm ZavBinder$/,/^(/s/create ih start sx sy mx/create ih start sy sx mx/' ZavBinder
mutate operand-path-pi-depth '/^(thm ZavBinder$/,/^(/s/(let d (BiS depth)/(let d depth/' ZavBinder
mutate operand-path-pi-mark '/^(thm ZavBinder$/,/^(/s/sx sz mx mz/sx sz mz mx/' ZavBinder
mutate operand-path-pi-route '/^(thm ZavBinder$/,/^(/s/domain kind fresh opened body/domain kind opened fresh body/' ZavBinder
mutate operand-path-pi-argument '/^(thm ZavBinder$/,/^(/s/depth x y S mid A j ty/depth y x S mid A j ty/' ZavBinder
mutate operand-path-pi-level '/^(thm ZavBinder$/,/^(/s/codeU codeV atU atT shape/codeV codeU atU atT shape/' ZavBinder
mutate operand-path-pi-site '/^(thm ZavBinder$/,/^(/s/codeU codeV atU atT shape/codeU codeV atT atU shape/' ZavBinder
mutate operand-path-lam-operands '/^(thm ZavLambda$/,/^(/s/create ih start sx sy mx/create ih start sy sx mx/' ZavLambda
mutate operand-path-lam-depth '/^(thm ZavLambda$/,/^(/s/(let d (BiS depth)/(let d depth/' ZavLambda
mutate operand-path-lam-mark '/^(thm ZavLambda$/,/^(/s/sx sz mx mz/sx sz mz mx/' ZavLambda
mutate operand-path-lam-route '/^(thm ZavLambda$/,/^(/s/domain kind fresh opened body/domain kind opened fresh body/' ZavLambda
mutate operand-path-lam-argument '/^(thm ZavLambda$/,/^(/s/depth x y S mid A j ty/depth y x S mid A j ty/' ZavLambda
mutate operand-path-lam-close '/^(thm ZavLambda$/,/^(/s/v ready nodes close/v nodes ready close/' ZavLambda
mutate operand-path-lam-exit '/^(thm ZavLambda$/,/^(/s/x t a F b H c v ready/x t a H b F c v ready/' ZavLambda
mutate operand-path-step-local '/^(thm ZavStep$/,/^(/s/local root depth S mid E r w/local root depth E mid S r w/' ZavStep
mutate operand-path-step-left '/^(thm ZavStep$/,/^(/s/loads S root start seen enough first second/loads S root start seen enough second first/' ZavStep
mutate operand-path-step-read '/^(thm ZavStep$/,/^(/s/loads S root start seen enough first second/loads S x start seen enough first second/' ZavStep
mutate operand-path-step-bounds '/^(thm ZavStep$/,/^(/s/arm root depth S budget E r w nat absent run/arm root depth S mid E r w nat absent run/' ZavStep
mutate operand-path-step-pi '/^(thm ZavStep$/,/^(/s/children (ZavPi word k tag)/children (ZavLam word k tag)/' ZavStep
mutate operand-path-step-lam '/^(thm ZavStep$/,/^(/s/children (ZavLam word k/children (ZavPi word k/' ZavStep
mutate operand-path-step-route '/^(thm ZavStep$/,/^(/s/root depth x y k S mid E r w act/root depth y x k S mid E r w act/' ZavStep
mutate operand-path-step-sorts '/^(thm ZavStep$/,/^(/s/writes ready nodes returned start seen act/writes ready nodes returned after seen act/' ZavStep
mutate operand-path-step-facts '/^(thm ZavStep$/,/^(/s/mid start after seen marked run absent cost result/mid after start seen marked run absent cost result/' ZavStep
mutate operand-path-step-leaf '/^(thm ZavStep$/,/^(/s/variables no tag act/variables tag no act/' ZavStep
mutate operand-path-step-bind '/^(thm ZavStep$/,/^(/s/right grew fields (pi/left grew fields (pi/' ZavStep
mutate operand-path-step-close '/^(thm ZavStep$/,/^(/s/left grew links (lam/right grew links (lam/' ZavStep
mutate operand-path-recursive-sequence '/^(thm ZavRecursive$/,/^(/s/effect write access index (openings table dom)/effect write access index (facts table dom)/' ZavRecursive
mutate operand-path-recursive-access '/^(thm ZavRecursive$/,/^(/s/loads locals ready nodes returned/locals loads ready nodes returned/' ZavRecursive
mutate operand-path-recursive-result '/^(thm ZavRecursive$/,/^(/s/loads locals ready nodes returned/loads locals ready nodes physical/' ZavRecursive
mutate operand-path-recursive-physical '/^(thm ZavRecursive$/,/^(/s/empty blank boot write types ticks physical/empty blank boot write types ticks returned/' ZavRecursive
mutate operand-path-recursive-classes '/^(thm ZavRecursive$/,/^(/s/(classes X ok) ok visible/(classes Y ok) ok visible/' ZavRecursive
mutate operand-path-recursive-transfer '/^(thm ZavRecursive$/,/^(/s/local paired logical/local paired guard/' ZavRecursive
mutate operand-path-recursive-memory '/^(thm ZavRecursive$/,/^(/s/back local paired memory layout/back local paired memory free/' ZavRecursive
mutate operand-path-recursive-rows '/^(thm ZavRecursive$/,/^(/s/stride headFrame shape (classes/stride frame shape (classes/' ZavRecursive
mutate operand-path-recursive-facts '/^(thm ZavRecursive$/,/^(/s/parsed openings fields/parsed openings facts/' ZavRecursive
mutate operand-path-recursive-mark '/^(thm ZavRecursive$/,/^(/s/origin hot (ZauMark mark)/origin mark (ZauMark hot)/' ZavRecursive
mutate operand-path-recursive-depth '/^(thm ZavRecursive$/,/^(/s/r w) nat marked/r w) marked nat/' ZavRecursive
mutate operand-path-recursive-budget '/^(thm ZavRecursive$/,/^(/s/S budget E r w) nat marked/S r E budget w) nat marked/' ZavRecursive
mutate operand-path-recursive-order '/^(thm ZavRecursive$/,/^(/s/stable quiet start finish seen nat/stable quiet finish start seen nat/' ZavRecursive
mutate operand-path-recursive-quote '/^(thm ZavRecursive$/,/^(/s/run rank constants qx qt/run rank constants qt qx/' ZavRecursive
mutate sort-path-index-edit-target '/^(thm ZawEdit$/,/^(/s/McKeep S U prefix y/McKeep S U prefix x/' ZawEdit
mutate sort-path-index-edit-field '/^(thm ZawEdit$/,/^(/s/McSetPointer S U McTypeAt/McSetPointer S U McHeadAt/' ZawEdit
mutate sort-path-index-edit-tag '/^(thm ZawEdit$/,/^(/s/(put McI) prefix types/(put McW) prefix types/' ZawEdit
mutate sort-path-index-edit-set '/^(thm ZawEdit$/,/^(/s/prefix types x y hit/prefix heads x y hit/' ZawEdit
mutate sort-path-index-edit-old '/^(thm ZawEdit$/,/^(/s/(prior x y) (valid x y)/(prior y x) (valid x y)/' ZawEdit
mutate sort-path-index-edit-new '/^(thm ZawEdit$/,/^(/s/(prior x y) (valid x y)/(prior x y) (valid y x)/' ZawEdit
mutate sort-path-index-blank-heap '/^(thm ZawBlank$/,/^(/s/ZawEdit S U McNone edit/ZawEdit U S McNone edit/' ZawBlank
mutate sort-path-index-blank-source '/^(thm ZawBlank$/,/^(/s/dead (McLive S y)/dead (McLive S x)/' ZawBlank
mutate sort-path-index-blank-state '/^(thm ZawBlank$/,/^(/s/dead (McLive S y)/dead (McLive U y)/' ZawBlank
mutate sort-path-index-head-tag '/^(thm ZawHead$/,/^(/s/ZawEdit S U (McOne McW t v)/ZawEdit S U (McOne McI t v)/' ZawHead
mutate sort-path-index-head-target '/^(thm ZawHead$/,/^(/s/k (McLive S b)/k (McLive S a)/' ZawHead
mutate sort-path-index-head-field '/^(thm ZawHead$/,/^(/s/McOne McW t v McI x y/McOne McW t v McW x y/' ZawHead
mutate sort-path-index-head-project '/^(thm ZawHead$/,/^(/s/k (McLive S b) (-> False False)/k (-> False False) (McLive S b)/' ZawHead
mutate sort-path-index-type-tag '/^(thm ZawType$/,/^(/s/ZawEdit S U (McOne McI t v)/ZawEdit S U (McOne McW t v)/' ZawType
mutate sort-path-index-type-target '/^(thm ZawType$/,/^(/s/(McLive S b)) value/(McLive S a)) value/' ZawType
mutate sort-path-index-type-state '/^(thm ZawType$/,/^(/s/(McLive S b)) value/(McLive U b)) value/' ZawType
mutate sort-path-index-type-source '/^(thm ZawType$/,/^(/s/McOne McI t v McI x y/McOne McI t v McI y x/' ZawType
mutate sort-path-index-boot-slot '/^(thm ZawBoot$/,/^(/s/view max slot L ptr origin tree/view max L slot ptr origin tree/' ZawBoot
mutate sort-path-index-boot-target '/^(thm ZawBoot$/,/^(/s/boot x y hit/boot y x hit/' ZawBoot
mutate sort-path-index-boot-live '/^(thm ZawBoot$/,/^(/s/left (McLive (view origin) y)/left (McLive (view origin) x)/' ZawBoot
mutate sort-path-index-boot-key '/^(thm ZawBoot$/,/^(/s/(McRow (view origin) y))/(McRow (view origin) x))/' ZawBoot
mutate sort-path-index-change-head '/^(thm ZawChange$/,/^(/s/heads H t v ready/heads H v t ready/' ZawChange
mutate sort-path-index-change-type '/^(thm ZawChange$/,/^(/s/types H t v ready/types H t t ready/' ZawChange
mutate sort-path-index-change-post '/^(thm ZawChange$/,/^(/s/ZawHead (view H) (view A)/ZawHead (view H) (view B)/' ZawChange
mutate sort-path-index-change-value '/^(thm ZawChange$/,/^(/s/value fit) value prior/value fit) seen prior/' ZawChange
mutate sort-path-index-change-location '/^(thm ZawChange$/,/^(/s/ZawType (view H) (view B)/ZawType (view H) (view A)/' ZawChange
mutate sort-path-index-change-tail '/^(thm ZawChange$/,/^(/s/pick t v H b exit tail/pick v t H b exit tail/' ZawChange
mutate sort-path-index-change-raw '/^(thm ZawChange$/,/^(/s/write goal store/write goal prior/' ZawChange
mutate sort-path-index-change-offset '/^(thm ZawChange$/,/^(/s/let j (FsSix a)/let j (FxFive a)/' ZawChange
mutate sort-path-index-reach-origin '/^(thm ZawReach$/,/^(/s/actual origin L ptr H boot reached live/actual H L ptr origin boot reached live/' ZawReach
mutate sort-path-index-reach-layout '/^(thm ZawReach$/,/^(/s/use bc bn B dc dn D setup/use bc bn D dc dn B setup/' ZawReach
mutate sort-path-index-reach-memos '/^(thm ZawReach$/,/^(/s/len max pick write types/len max pick types write/' ZawReach
mutate sort-path-index-reach-counter '/^(thm ZawReach$/,/^(/s/pick slot h b G c v live/pick slot h c G b v live/' ZawReach
mutate sort-path-index-reach-live '/^(thm ZawReach$/,/^(/s/quiet X prior bound ZawLive/quiet X prior bound ZasLive/' ZawReach
mutate sort-path-index-reach-allocation '/^(thm ZawReach$/,/^(/s/blank (word i) x y h b G c v call/blank (word i) y x h b G c v call/' ZawReach
mutate sort-path-app-tag '/^(thm ZawApp$/,/^(/s/tag (McWordEq k (word Pk10))/tag (McWordEq k (word Pk11))/' ZawApp
mutate sort-path-app-side '/^(thm ZawApp$/,/^(/s/left (no Pk10)/right (no Pk10)/' ZawApp
mutate sort-path-app-tail '/^(thm ZawApp$/,/^(/s/And (no Pk10) (no Pk11)/And (no Pk11) (no Pk10)/' ZawApp
mutate sort-path-app-leaf '/^(thm ZawApp$/,/^(/s/right (no Pk8)/left (no Pk8)/' ZawApp
mutate sort-path-let-tag '/^(thm ZawLet$/,/^(/s/tag (McWordEq k (word Pk11))/tag (McWordEq k (word Pk10))/' ZawLet
mutate sort-path-let-side '/^(thm ZawLet$/,/^(/s/right (no Pk10)/left (no Pk10)/' ZawLet
mutate sort-path-let-tail '/^(thm ZawLet$/,/^(/s/And (no Pk10) (no Pk11)/And (no Pk11) (no Pk10)/' ZawLet
mutate sort-path-let-leaf '/^(thm ZawLet$/,/^(/s/right (no Pk9)/left (no Pk9)/' ZawLet
mutate sort-path-operands-probe '/^(thm ZawOperands$/,/^(/s/left (BiLt (FsSix i)/left (BiLt (FxFive i)/' ZawOperands
mutate sort-path-operands-column '/^(thm ZawOperands$/,/^(/s/McPointer McTypeAt/McPointer McHeadAt/' ZawOperands
mutate sort-path-operands-frame '/^(thm ZawOperands$/,/^(/s/stride frame ready seen/stride frame seen ready/' ZawOperands
mutate sort-path-operands-early '/^(thm ZawOperands$/,/^(/s/(FxFive i) n five/(FxFive i) n six/' ZawOperands
mutate sort-path-operands-late '/^(thm ZawOperands$/,/^(/s/(FgThird i) n three/(FgThird i) n four/' ZawOperands
mutate sort-path-operands-first '/^(thm ZawOperands$/,/^(/s/(BiS (BiS i)) n second/(BiS i) n second/' ZawOperands
mutate sort-path-operands-order '/^(thm ZawOperands$/,/^(/s/tag first second binary/tag second first binary/' ZawOperands
mutate sort-path-operands-tag '/^(thm ZawOperands$/,/^(/s/tag first second binary/first first second binary/' ZawOperands
mutate sort-path-head-hit-active '/^(thm ZawHeadHit$/,/^(/s/live t memo/live memo t/' ZawHeadHit
mutate sort-path-head-hit-source '/^(thm ZawHeadHit$/,/^(/s/access S t before seen/access S memo before seen/' ZawHeadHit
mutate sort-path-head-hit-syntax '/^(thm ZawHeadHit$/,/^(/s/classes memo active row/classes t active row/' ZawHeadHit
mutate sort-path-head-hit-zero '/^(thm ZawHeadHit$/,/^(/s/zero (McWordEq memo McZero)/zero (McWordEq t McZero)/' ZawHeadHit
mutate sort-path-head-hit-exit '/^(thm ZawHeadHit$/,/^(/s/(KzSeen view H u)/(KzSeen view S u)/' ZawHeadHit
mutate sort-path-head-bound-value '/^(thm ZawHeadBound$/,/^(/s/(left (McLive (view L) w)/(left (McLive (view L) t)/' ZawHeadBound
mutate sort-path-head-bound-store '/^(thm ZawHeadBound$/,/^(/s/write ready seen/write ready value/' ZawHeadBound
mutate sort-path-head-bound-direction '/^(thm ZawHeadBound$/,/^(/s/ZasCarry view L G w path value/ZasCarry view G L w path value/' ZawHeadBound
mutate sort-path-head-bound-exit '/^(thm ZawHeadBound$/,/^(/s/(KzSeen view G u)/(KzSeen view G w)/' ZawHeadBound
mutate sort-path-head-resume-arguments '/^(thm ZawHeadResume$/,/^(/s/effect y x BiZ BiZ/effect x y BiZ BiZ/' ZawHeadResume
mutate sort-path-head-resume-open '/^(thm ZawHeadResume$/,/^(/s/opened safe sy sx/opened safe sx sy/' ZawHeadResume
mutate sort-path-head-resume-depth '/^(thm ZawHeadResume$/,/^(/s/below z (BiS d) H j/below z d H j/' ZawHeadResume
mutate sort-path-head-resume-budget '/^(thm ZawHeadResume$/,/^(/s/below z (BiS d) H j/below z (BiS d) H k/' ZawHeadResume
mutate sort-path-head-resume-prefix '/^(thm ZawHeadResume$/,/^(/s/ZarPrep view lo F H trail/ZarPrep view lo S H trail/' ZawHeadResume
mutate sort-path-head-resume-preserve '/^(thm ZawHeadResume$/,/^(/s/ZasCarry view S L t steps seen/ZasCarry view S L w steps seen/' ZawHeadResume
mutate sort-path-head-resume-join '/^(thm ZawHeadResume$/,/^(/s/ZasJoin view lo S L G v steps last/ZasJoin view lo S L G w steps last/' ZawHeadResume
mutate sort-path-head-beta-fn '/^(thm ZawHeadBeta$/,/^(/s/below x (BiS d) S mid/below y (BiS d) S mid/' ZawHeadBeta
mutate sort-path-head-beta-tag '/^(thm ZawHeadBeta$/,/^(/s/(ZawApp word (XzTag/(ZawLet word (XzTag/' ZawHeadBeta
mutate sort-path-head-beta-body '/^(thm ZawHeadBeta$/,/^(/s/(let u (XzArg idx addr F f)/(let u (XzFun idx addr F f)/' ZawHeadBeta
mutate sort-path-head-beta-heap '/^(thm ZawHeadBeta$/,/^(/s/kids F f safe sf/kids S f safe sf/' ZawHeadBeta
mutate sort-path-head-beta-lambda '/^(thm ZawHeadBeta$/,/^(/s/ZavLam word (XzTag idx addr F f)/ZavLam word (XzTag idx addr S f)/' ZawHeadBeta
mutate sort-path-head-beta-carry '/^(thm ZawHeadBeta$/,/^(/s/ZasCarry view S F y prefix sy/ZasCarry view S F y prefix sx/' ZawHeadBeta
mutate sort-path-head-beta-argument '/^(thm ZawHeadBeta$/,/^(/s/t d S u y F k H j z/t d S y u F k H j z/' ZawHeadBeta
mutate sort-path-head-reduce-hit '/^(thm ZawHeadReduce$/,/^(/s/(classes S before)/(classes G before)/' ZawHeadReduce
mutate sort-path-head-reduce-miss '/^(thm ZawHeadReduce$/,/^(/s/(ZawLet word k isLet)/(ZawApp word k isLet)/' ZawHeadReduce
mutate sort-path-head-reduce-let '/^(thm ZawHeadReduce$/,/^(/s/t d S y x S mid/t d S x y S mid/' ZawHeadReduce
mutate sort-path-head-reduce-children '/^(thm ZawHeadReduce$/,/^(/s/before sy sx/before sx sy/' ZawHeadReduce
mutate sort-path-head-reduce-app '/^(thm ZawHeadReduce$/,/^(/s/t d S G n v mid kids/t d S G mid v n kids/' ZawHeadReduce
mutate sort-path-head-reduce-leaf '/^(thm ZawHeadReduce$/,/^(/s/(idx t) t S mid ok leaf/(idx t) x S mid ok leaf/' ZawHeadReduce
mutate sort-path-head-run-operand '/^(thm ZawHeadRun$/,/^(/s/kids S t ready seen/kids S t seen ready/' ZawHeadRun
mutate sort-path-head-run-replace '/^(thm ZawHeadRun$/,/^(/s/loads nodes returned/loads returned nodes/' ZawHeadRun
mutate sort-path-head-run-slot '/^(thm ZawHeadRun$/,/^(/s/effect write access index/effect access write index/' ZawHeadRun
mutate sort-path-head-run-classification '/^(thm ZawHeadRun$/,/^(/s/effect write access index classes/effect write access index index/' ZawHeadRun
mutate sort-path-head-run-output '/^(thm ZawHeadRun$/,/^(/s/left (ZasDone view lo S G v)/right (ZasDone view lo S G v)/' ZawHeadRun
mutate sort-path-local-tag '/^(thm ZawLocal$/,/^(/s/word If12/word Pk11/' ZawLocal
mutate sort-path-local-field '/^(thm ZawLocal$/,/^(/s/max (idx t) y/max (idx t) x/' ZawLocal
mutate sort-path-local-budget '/^(thm ZawLocal$/,/^(/s/S mid (CxExit E r w)/S r (CxExit E r w)/' ZawLocal
mutate sort-path-local-target '/^(thm ZawLocal$/,/^(/s/pick t y S S mid/pick t x S S mid/' ZawLocal
mutate sort-path-local-change '/^(thm ZawLocal$/,/^(/s/change writes seen/writes change seen/' ZawLocal
mutate sort-path-local-prefix '/^(thm ZawLocal$/,/^(/s/PnIdentity (view S)/PnIdentity (view E)/' ZawLocal
mutate sort-path-local-result '/^(thm ZawLocal$/,/^(/s/start active save/start seen save/' ZawLocal
mutate sort-path-sort-level '/^(thm ZawSort$/,/^(/s/next (word (BiS (idx x)))/next (word (idx x))/' ZawSort
mutate sort-path-sort-shape '/^(thm ZawSort$/,/^(/s/node tag next zero/node tag zero next/' ZawSort
mutate sort-path-sort-constructor '/^(thm ZawSort$/,/^(/s/nodes tag next zero S mid H/nodes tag next zero H mid H/' ZawSort
mutate sort-path-sort-result '/^(thm ZawSort$/,/^(/s/pick root v S H c E r w/pick root w S H c E r w/' ZawSort
mutate sort-path-sort-budget '/^(thm ZawSort$/,/^(/s/root v S H c E/root v S H mid E/' ZawSort
mutate sort-path-sort-prefix '/^(thm ZawSort$/,/^(/s/ZauBefore (view S) (view H)/ZauBefore (view H) (view S)/' ZawSort
mutate sort-path-sort-guard '/^(thm ZawSort$/,/^(/s/ready tag next zero S mid H c v made/ready tag next zero S mid S c v made/' ZawSort
mutate sort-path-sort-returned '/^(thm ZawSort$/,/^(/s/returned tag next zero S mid H c v made/returned tag next zero S mid H c root made/' ZawSort
mutate sort-path-product-depth '/^(thm ZawBinder$/,/^(/s/BiNext BiZ depth nat/nat/' ZawBinder
mutate sort-path-product-kids '/^(thm ZawBinder$/,/^(/s/track depth x y S/track depth y x S/' ZawBinder
mutate sort-path-product-opened '/^(thm ZawBinder$/,/^(/s/N n z F b t/N n y F b t/' ZawBinder
mutate sort-path-product-order '/^(thm ZawBinder$/,/^(/s/kids domain kind fresh opened body/kids body kind fresh opened domain/' ZawBinder
mutate sort-path-product-domain-mark '/^(thm ZawBinder$/,/^(/s/deeper mx/deeper mz/' ZawBinder
mutate sort-path-product-body-mark '/^(thm ZawBinder$/,/^(/s/deeper mz/deeper mx/' ZawBinder
mutate sort-path-product-domain-heap '/^(thm ZawBinder$/,/^(/s/ZawFill view lo site S ty A/ZawFill view lo site S ty B/' ZawBinder
mutate sort-path-product-domain-type '/^(thm ZawBinder$/,/^(/s/ZawFill view lo site S ty/ZawFill view lo site S t/' ZawBinder
mutate sort-path-product-domain-source '/^(thm ZawBinder$/,/^(/s/doneA atU/doneF atU/' ZawBinder
mutate sort-path-product-domain-fuel '/^(thm ZawBinder$/,/^(/s/j B l level doneA/mid B l level doneA/' ZawBinder
mutate sort-path-product-levels '/^(thm ZawBinder$/,/^(/s/codeU codeV/codeV codeU/' ZawBinder
mutate sort-path-product-body-source '/^(thm ZawBinder$/,/^(/s/doneF atT/doneA atT/' ZawBinder
mutate sort-path-product-body-sort '/^(thm ZawBinder$/,/^(/s/doneF atT/doneF atU/' ZawBinder
mutate sort-path-product-body-heap '/^(thm ZawBinder$/,/^(/s/ZawFill view lo site S t F/ZawFill view lo site S t G/' ZawBinder
mutate sort-path-product-body-type '/^(thm ZawBinder$/,/^(/s/ZawFill view lo site S t F/ZawFill view lo site S ty F/' ZawBinder
mutate sort-path-lambda-depth '/^(thm ZawLambda$/,/^(/s/BiNext BiZ depth nat/nat/' ZawLambda
mutate sort-path-lambda-kids '/^(thm ZawLambda$/,/^(/s/track depth x y S/track depth y x S/' ZawLambda
mutate sort-path-lambda-opened '/^(thm ZawLambda$/,/^(/s/N n z F b t/N n y F b t/' ZawLambda
mutate sort-path-lambda-order '/^(thm ZawLambda$/,/^(/s/kids domain kind fresh opened body/kids body kind fresh opened domain/' ZawLambda
mutate sort-path-lambda-domain-mark '/^(thm ZawLambda$/,/^(/s/deeper mx/deeper mz/' ZawLambda
mutate sort-path-lambda-body-mark '/^(thm ZawLambda$/,/^(/s/deeper mz/deeper mx/' ZawLambda
mutate sort-path-lambda-domain-heap '/^(thm ZawLambda$/,/^(/s/ZawFill view lo site S ty A/ZawFill view lo site S ty B/' ZawLambda
mutate sort-path-lambda-domain-type '/^(thm ZawLambda$/,/^(/s/ZawFill view lo site S ty/ZawFill view lo site S t/' ZawLambda
mutate sort-path-lambda-domain-source '/^(thm ZawLambda$/,/^(/s/doneA atU/doneF atU/' ZawLambda
mutate sort-path-lambda-domain-fuel '/^(thm ZawLambda$/,/^(/s/j B l level doneA/mid B l level doneA/' ZawLambda
mutate sort-path-lambda-close '/^(thm ZawLambda$/,/^(/s/LxTail word idx addr len node x t a/LxTail word idx addr len node x ty a/' ZawLambda
mutate sort-path-lambda-save '/^(thm ZawLambda$/,/^(/s/pick root v H c E r w/pick root t H c E r w/' ZawLambda
mutate sort-path-pi-tag '/^(thm ZawPi$/,/^(/s/right (McWordEq k (word Pk8))/right (McWordEq k (word Pk9))/' ZawPi
mutate sort-path-pi-fields '/^(thm ZawPi$/,/^(/s/tracked x y S mid/tracked y x S mid/' ZawPi
mutate sort-path-pi-depth '/^(thm ZawPi$/,/^(/s/body (infer z (BiS depth)/body (infer z depth/' ZawPi
mutate sort-path-pi-recursion '/^(thm ZawPi$/,/^(/s/start kids domain kind fresh opened body/start kids body kind fresh opened domain/' ZawPi
mutate sort-path-pi-read-type '/^(thm ZawPi$/,/^(/s/read S t F b/read S ty F b/' ZawPi
mutate sort-path-pi-read-level '/^(thm ZawPi$/,/^(/s/G q level2 sf kind2/G q level sf kind2/' ZawPi
mutate sort-path-pi-choice '/^(thm ZawPi$/,/^(/s/ZarChoice view lo word idx node level level2/ZarChoice view lo word idx node level2 level/' ZawPi
mutate sort-path-pi-result '/^(thm ZawPi$/,/^(/s/c v returned picked/c t returned picked/' ZawPi
mutate sort-path-pi-prefix '/^(thm ZawPi$/,/^(/s/(view H) sg gh/(view H) gh sg/' ZawPi
mutate sort-path-pi-save '/^(thm ZawPi$/,/^(/s/root v S H c E r w/root v S G q E r w/' ZawPi
mutate sort-path-lam-tag '/^(thm ZawLam$/,/^(/s/right (McWordEq k (word Pk9))/right (McWordEq k (word Pk8))/' ZawLam
mutate sort-path-lam-fields '/^(thm ZawLam$/,/^(/s/tracked x y S mid/tracked y x S mid/' ZawLam
mutate sort-path-lam-depth '/^(thm ZawLam$/,/^(/s/domain (infer x (BiS depth)/domain (infer x depth/' ZawLam
mutate sort-path-lam-open '/^(thm ZawLam$/,/^(/s/y a C m N n z/x a C m N n z/' ZawLam
mutate sort-path-lam-recursion '/^(thm ZawLam$/,/^(/s/start kids domain kind fresh opened body/start kids domain kind opened fresh body/' ZawLam
mutate sort-path-lam-close '/^(thm ZawLam$/,/^(/s/ZarClose view lo word idx addr len node x t a/ZarClose view lo word idx addr len node x a t/' ZawLam
mutate sort-path-lam-budget '/^(thm ZawLam$/,/^(/s/LzCode word idx addr len node x t a F b/LzCode word idx addr len node x t a F c/' ZawLam
mutate sort-path-lam-product '/^(thm ZawLam$/,/^(/s/ready (word Pk8) x u/ready (word Pk9) x u/' ZawLam
mutate sort-path-lam-result '/^(thm ZawLam$/,/^(/s/returned (word Pk8) x u/returned (word Pk8) x t/' ZawLam
mutate sort-path-lam-prefix '/^(thm ZawLam$/,/^(/s/(view H) sf fh/(view H) fh sf/' ZawLam
mutate sort-path-cases-fields '/^(thm ZawCases$/,/^(/s/head tail root depth k x y S mid/head tail root depth k y x S mid/' ZawCases
mutate sort-path-cases-sort '/^(thm ZawCases$/,/^(/s/pick node root x S mid E r w/pick node root y S mid E r w/' ZawCases
mutate sort-path-cases-fresh '/^(thm ZawCases$/,/^(/s/writes ready nodes returned start seen act/writes ready returned nodes start seen act/' ZawCases
mutate sort-path-cases-local '/^(thm ZawCases$/,/^(/s/locals root depth S mid E r w/locals root depth E mid E r w/' ZawCases
mutate sort-path-cases-input '/^(thm ZawCases$/,/^(/s/ZawLocal inj sep view lo word idx addr len max pick root depth k x y/ZawLocal inj sep view lo word idx addr len max pick root depth k y x/' ZawCases
mutate sort-path-cases-pi '/^(thm ZawCases$/,/^(/s/ZavPi word k tag/ZavLam word k tag/' ZawCases
mutate sort-path-cases-operand '/^(thm ZawCases$/,/^(/s/kids S root start seen (ZavPi/kids S x start seen (ZavPi/' ZawCases
mutate sort-path-cases-route '/^(thm ZawCases$/,/^(/s/root depth x y k S mid E r w act/root depth y x k S mid E r w act/' ZawCases
mutate sort-path-cases-lambda '/^(thm ZawCases$/,/^(/s/left (McWordEq k (word Pk9))/left (McWordEq k (word Pk8))/' ZawCases
mutate sort-path-cases-body '/^(thm ZawCases$/,/^(/s/kids S root start seen (ZavLam/kids E root start seen (ZavLam/' ZawCases
mutate sort-path-cases-tag '/^(thm ZawCases$/,/^(/s/ZavLam word k tag/ZavLam word x tag/' ZawCases
mutate sort-path-run-bound '/^(thm ZawRun$/,/^(/s/BiLe depth FgLimit/BiLe FgLimit depth/' ZawRun
mutate sort-path-run-depth '/^(thm ZawRun$/,/^(/s/(property (BiS depth))/(property depth)/' ZawRun
mutate sort-path-run-memo '/^(thm ZawRun$/,/^(/s/ZafMemo idx addr S root/ZafMemo idx addr E root/' ZawRun
mutate sort-path-run-choice '/^(thm ZawRun$/,/^(/s/idx memo McZero back goal/idx root McZero back goal/' ZawRun
mutate sort-path-run-miss '/^(thm ZawRun$/,/^(/s/S budget E r w nat absent run/S r E budget w nat absent run/' ZawRun
mutate sort-path-run-charge '/^(thm ZawRun$/,/^(/s/FgCost FgLimit depth budget mid/FgCost FgLimit depth mid budget/' ZawRun
mutate sort-path-run-descend '/^(thm ZawRun$/,/^(/s/arm root depth S budget E r w nat run/arm root (BiS depth) S budget E r w nat run/' ZawRun
mutate sort-path-run-recursive '/^(thm ZawRun$/,/^(/s/slot node infer head depth/slot node head infer depth/' ZawRun
mutate sort-path-run-open '/^(thm ZawRun$/,/^(/s/loads ready nodes returned read create ih/loads ready nodes returned create read ih/' ZawRun
mutate sort-path-run-mid '/^(thm ZawRun$/,/^(/s/slot node head root depth S mid E r w/slot node head root depth S budget E r w/' ZawRun
mutate sort-path-run-hit '/^(thm ZawRun$/,/^(/s/ZawHit inj sep view lo idx addr len max arm root depth S budget E r w/ZawHit inj sep view lo idx addr len max arm root depth E budget S r w/' ZawRun
mutate sort-path-dispatch-root-depth '/^(thm ZawDispatch$/,/^(/s/nat (BiNat depth) marked/nat (BiNat mid) marked/' ZawDispatch
mutate sort-path-dispatch-initial-charge '/^(thm ZawDispatch$/,/^(/s/facts root depth S budget/facts root depth S mid/' ZawDispatch
mutate sort-path-dispatch-guard '/^(thm ZawDispatch$/,/^(/s/mid start after seen marked/mid after start seen marked/' ZawDispatch
mutate sort-path-dispatch-tag '/^(thm ZawDispatch$/,/^(/s/(let k (XzTag/(let k (XzFun/' ZawDispatch
mutate sort-path-dispatch-x '/^(thm ZawDispatch$/,/^(/s/(let x (XzFun/(let x (XzArg/' ZawDispatch
mutate sort-path-dispatch-y '/^(thm ZawDispatch$/,/^(/s/(let y (XzArg/(let y (XzFun/' ZawDispatch
mutate sort-path-dispatch-memo '/^(thm ZawDispatch$/,/^(/s/(ZafMemo idx addr S root)/(ZafMemo idx addr E root)/' ZawDispatch
mutate sort-path-dispatch-sort '/^(thm ZawDispatch$/,/^(/s/(give sorts/(give products/' ZawDispatch
mutate sort-path-dispatch-pi-child '/^(thm ZawDispatch$/,/^(/s/(ZavPi word k tag)/(ZavLam word k tag)/' ZawDispatch
mutate sort-path-dispatch-pi-skip '/^(thm ZawDispatch$/,/^(/s/products no skip tag act/products skip no tag act/' ZawDispatch
mutate sort-path-dispatch-lambda-child '/^(thm ZawDispatch$/,/^(/s/(ZavLam word k/(ZavPi word k/' ZawDispatch
mutate sort-path-dispatch-lambda-route '/^(thm ZawDispatch$/,/^(/s/root depth x y k S mid E r w act/root depth y x k S mid E r w act/' ZawDispatch
mutate sort-path-dispatch-lambda-tag '/^(thm ZawDispatch$/,/^(/s/(McWordEq k (word Pk9))/(McWordEq k (word Pk8))/' ZawDispatch
mutate sort-path-dispatch-lambda-skip '/^(thm ZawDispatch$/,/^(/s/binders no skip other act/binders no other skip act/' ZawDispatch
mutate sort-path-dispatch-pi-ref '/^(thm ZawDispatch$/,/^(/s/(let fields (both (ZauMark mark)/(let fields (both (ZauMark head)/' ZawDispatch
mutate sort-path-dispatch-lambda-site '/^(thm ZawDispatch$/,/^(/s/(let links (simple (ZauMark mark) (ZawFull view lo site)/(let links (simple (ZauMark mark) site)/' ZawDispatch
mutate sort-path-guard-charge '/^(thm ZawGuard$/,/^(/s/change t v H b E c w/change t v H c E b w/' ZawGuard
mutate sort-path-guard-cells '/^(thm ZawGuard$/,/^(/s/change t v H b E c w/change v t H b E c w/' ZawGuard
mutate sort-path-guard-bound '/^(thm ZawGuard$/,/^(/s/FsSix (idx t)/FgThird (idx t)/' ZawGuard
mutate sort-path-guard-write '/^(thm ZawGuard$/,/^(/s/inl tail raw save/inr tail raw save/' ZawGuard
mutate sort-path-guard-exit '/^(thm ZawGuard$/,/^(/s/CxExit E c w/CxExit E c v/' ZawGuard
mutate sort-path-save-root '/^(thm ZawSave$/,/^(/s/H root prefix seen/H v prefix seen/' ZawSave
mutate sort-path-save-shift '/^(thm ZawSave$/,/^(/s/prior target st save/prior st target save/' ZawSave
mutate sort-path-save-before '/^(thm ZawSave$/,/^(/s/H E v tail st/H E v prefix st/' ZawSave
mutate sort-path-save-index '/^(thm ZawSave$/,/^(/s/FsSix (idx root)/FsSix (idx v)/' ZawSave
mutate sort-path-save-result '/^(thm ZawSave$/,/^(/s/(CxExit E r w) save/(CxExit E r root) save/' ZawSave
mutate sort-path-save-slot '/^(thm ZawSave$/,/^(/s/FgThird (idx v)/FsSix (idx v)/' ZawSave
mutate sort-path-save-path '/^(thm ZawSave$/,/^(/s/(view E) prefix tail/(view E) tail prefix/' ZawSave
mutate sort-path-observe-target '/^(thm ZawObserve$/,/^(/s/t m (stored nz)/m t (stored nz)/' ZawObserve
mutate sort-path-observe-column '/^(thm ZawObserve$/,/^(/s/McPointer McTypeAt/McPointer McHeadAt/' ZawObserve
mutate sort-path-observe-read '/^(thm ZawObserve$/,/^(/s/FsSix (idx t)/FsSix (idx m)/' ZawObserve
mutate sort-path-observe-absent '/^(thm ZawObserve$/,/^(/s/McWordEq m McZero/McWordEq t McZero/' ZawObserve
mutate sort-path-observe-classes '/^(thm ZawObserve$/,/^(/s/classes S ready m live/classes S ready t live/' ZawObserve
mutate sort-path-hit-choice '/^(thm ZawHit$/,/^(/s/arm root depth k x y/arm root depth k y x/' ZawHit
mutate sort-path-hit-charge '/^(thm ZawHit$/,/^(/s/dispatch S budget E r w/dispatch S r E budget w/' ZawHit
mutate sort-path-hit-epoch '/^(thm ZawHit$/,/^(/s/ZafMemo idx addr S root/ZafMemo idx addr E root/' ZawHit
mutate sort-path-hit-relation '/^(thm ZawHit$/,/^(/s/(view S) (view S)/(view S) (view E)/' ZawHit
mutate sort-path-hit-index '/^(thm ZawHit$/,/^(/s/index S root start seen/index S m start seen/' ZawHit
mutate sort-path-fill-call '/^(thm ZawFill$/,/^(/s/(site t A j B l level)/(site t B j A l level)/' ZawFill
mutate sort-path-fill-guard '/^(thm ZawFill$/,/^(/s/ready (lo A)/ready (lo B)/' ZawFill
mutate sort-path-fill-path '/^(thm ZawFill$/,/^(/s/McPrefix (view S) (view A)/McPrefix (view A) (view S)/' ZawFill
mutate sort-path-read-depth '/^(thm ZawReadSort$/,/^(/s/post t BiZ A j/post t j A j/' ZawReadSort
mutate sort-path-read-tag '/^(thm ZawReadSort$/,/^(/s/XzTag idx addr B u/XzTag idx addr A u/' ZawReadSort
mutate sort-path-read-head '/^(thm ZawReadSort$/,/^(/s/XzFun idx addr B u/XzArg idx addr B u/' ZawReadSort
mutate sort-path-read-operand '/^(thm ZawReadSort$/,/^(/s/post t BiZ A/post level BiZ A/' ZawReadSort
mutate sort-path-read-start '/^(thm ZawReadSort$/,/^(/s/ZauBefore (view A)/ZauBefore (view S)/' ZawReadSort
mutate sort-path-prior-result '/^(thm ZawPrior$/,/^(/s/(KzSeen view F t)/(KzSeen view S t)/' ZawPrior
mutate sort-path-prior-prefix '/^(thm ZawPrior$/,/^(/s/(view F) path/(view N) path/' ZawPrior
mutate sort-path-along-domain '/^(thm ZawAlong$/,/^(/s/ih x S mid A/ih y S mid A/' ZawAlong
mutate sort-path-along-arity '/^(thm ZawAlong$/,/^(/s/(word Pk3) x B/(word Pk3) y B/' ZawAlong
mutate sort-path-along-sequence '/^(thm ZawAlong$/,/^(/s/read S ty A j B l/read S ty A l B j/' ZawAlong
mutate sort-path-along-carry '/^(thm ZawAlong$/,/^(/s/ZavKeep view S C y sc sy/ZavKeep view S C x sc sy/' ZawAlong
mutate sort-path-along-open '/^(thm ZawAlong$/,/^(/s/okC syC saC opened/okC saC syC opened/' ZawAlong
mutate sort-path-along-move '/^(thm ZawAlong$/,/^(/s/ZarMove view lo C N/ZarMove view lo N C/' ZawAlong
mutate sort-path-along-body '/^(thm ZawAlong$/,/^(/s/ih z N n F b t/ih y N n F b t/' ZawAlong
mutate sort-path-along-path '/^(thm ZawAlong$/,/^(/s/sn (ih z N n/sc (ih z N n/' ZawAlong
mutate sort-path-tracked-recursion '/^(thm ZawTracked$/,/^(/s/run (BiS depth)/run depth/' ZawTracked
mutate sort-path-tracked-output '/^(thm ZawTracked$/,/^(/s/N n z F b t/N n t F b z/' ZawTracked
mutate sort-path-tracked-infer '/^(thm ZawTracked$/,/^(/s/node infer head depth/node head infer depth/' ZawTracked
mutate sort-path-physical-epoch '/^(thm ZawPhysical$/,/^(/s/slot actual origin L ptr/slot bare origin L ptr/' ZawPhysical
mutate sort-path-physical-translation '/^(thm ZawPhysical$/,/^(/s/local paired sim plain/local paired sim closed/' ZawPhysical
mutate sort-path-physical-origin '/^(thm ZawPhysical$/,/^(/s/empty blank boot write types ticks physical/empty blank boot write types ticks returned/' ZawPhysical
mutate sort-path-physical-rows '/^(thm ZawPhysical$/,/^(/s/local paired memory layout/local paired memory logical/' ZawPhysical
mutate sort-path-physical-children '/^(thm ZawPhysical$/,/^(/s/lo stride headFrame loads/lo stride frame loads/' ZawPhysical
mutate sort-path-physical-index '/^(thm ZawPhysical$/,/^(/s/headFrame tab classes/headFrame index classes/' ZawPhysical
mutate sort-path-physical-head '/^(thm ZawPhysical$/,/^(/s/write access index classes/write access tab classes/' ZawPhysical
mutate sort-path-physical-result '/^(thm ZawPhysical$/,/^(/s/kids nodes returned write/kids nodes physical write/' ZawPhysical
mutate sort-path-physical-read '/^(thm ZawPhysical$/,/^(/s/len max head post/len max head cache/' ZawPhysical
mutate sort-path-physical-change '/^(thm ZawPhysical$/,/^(/s/read create change types cache/read create change write cache/' ZawPhysical
mutate sort-path-physical-track '/^(thm ZawPhysical$/,/^(/s/returned read create run/returned read create kids/' ZawPhysical
mutate sort-path-physical-paths '/^(thm ZawPhysical$/,/^(/s/all paths run track/all paths track run/' ZawPhysical
mutate sort-path-recursive-heap '/^(thm ZawRecursive$/,/^(/s/init frame blank quiet shape layout/init frame blank quiet shape leaf/' ZawRecursive
mutate sort-path-recursive-children '/^(thm ZawRecursive$/,/^(/s/left children (And all paths) result/right children (And all paths) result/' ZawRecursive
mutate sort-path-recursive-track '/^(thm ZawRecursive$/,/^(/s/right all paths/left all paths/' ZawRecursive
mutate sort-path-recursive-domain '/^(thm ZawRecursive$/,/^(/s/kids track (facts table dom)/kids track (openings table dom)/' ZawRecursive
mutate sort-path-recursive-site '/^(thm ZawRecursive$/,/^(/s/mark site p atoms table levels kids/hot site p atoms table levels kids/' ZawRecursive
mutate sort-path-recursive-fields '/^(thm ZawRecursive$/,/^(/s/parsed openings fields/parsed openings facts/' ZawRecursive
mutate sort-path-recursive-mark '/^(thm ZawRecursive$/,/^(/s/origin hot (ZauMark mark)/origin mark (ZauMark hot)/' ZawRecursive
mutate sort-path-recursive-order '/^(thm ZawRecursive$/,/^(/s/stable quiet start finish seen nat/stable quiet finish start seen nat/' ZawRecursive
mutate sort-path-recursive-budget '/^(thm ZawRecursive$/,/^(/s/S budget E r w) nat marked/S r E budget w) nat marked/' ZawRecursive
mutate sort-path-recursive-quote '/^(thm ZawRecursive$/,/^(/s/run rank constants qx qt/run rank constants qt qx/' ZawRecursive
mutate reduction-path-depth-limit '/^(thm ZaxDepth$/,/^(/s/^        limit)/        (BiSelf BiZ))/' ZaxDepth
mutate reduction-path-depth-bound '/^(thm ZaxDepth$/,/^(/s/left (BiLe d HmHeadLimit)/left (BiLe b HmHeadLimit)/' ZaxDepth
mutate reduction-path-depth-pred '/^(thm ZaxDepth$/,/^(/s/NsPred inj sep k next/NsPred inj sep d next/' ZaxDepth
mutate reduction-path-depth-step '/^(thm ZaxDepth$/,/^(/s/prev (NsPred inj sep k next)/prev next/' ZaxDepth
mutate reduction-path-let-order '/^(thm ZaxLet$/,/^(/s/effect y x BiZ/effect x y BiZ/' ZaxLet
mutate reduction-path-let-heap '/^(thm ZaxLet$/,/^(/s/S mid H j z run start/H mid S j z run start/' ZaxLet
mutate reduction-path-let-children '/^(thm ZaxLet$/,/^(/s/start sy sx goal/start sx sy goal/' ZaxLet
mutate reduction-path-let-result '/^(thm ZaxLet$/,/^(/s/ZarMove view lo S H/ZarMove view lo H S/' ZaxLet
mutate reduction-path-beta-heap '/^(thm ZaxBeta$/,/^(/s/kids F f safe sf/kids S f safe sf/' ZaxBeta
mutate reduction-path-beta-operand '/^(thm ZaxBeta$/,/^(/s/ZasCarry view S F a prefix sa/ZasCarry view S F x prefix sa/' ZaxBeta
mutate reduction-path-beta-read '/^(thm ZaxBeta$/,/^(/s/(XzArg idx addr F f)/(XzFun idx addr F f)/' ZaxBeta
mutate reduction-path-beta-tag '/^(thm ZaxBeta$/,/^(/s/(word Pk9)/(word Pk8)/' ZaxBeta
mutate reduction-path-beta-entry '/^(thm ZaxBeta$/,/^(/s/F k H j z opened safe body/F k H j z opened before body/' ZaxBeta
mutate reduction-path-beta-return '/^(thm ZaxBeta$/,/^(/s/ZarMove view lo F H/ZarMove view lo S H/' ZaxBeta
mutate reduction-path-head-let '/^(thm ZaxHead$/,/^(/s/ZawLet word k isLet/ZawApp word k isLet/' ZaxHead
mutate reduction-path-head-opened '/^(thm ZaxHead$/,/^(/s/H j z L m w opened child/H j w L m z opened child/' ZaxHead
mutate reduction-path-head-charge '/^(thm ZaxHead$/,/^(/s/ZaxDepth inj sep d b mid paid/ZaxDepth inj sep d mid b paid/' ZaxHead
mutate reduction-path-head-depth '/^(thm ZaxHead$/,/^(/s/post x (BiS d) S/post x d S/' ZaxHead
mutate reduction-path-head-entry '/^(thm ZaxHead$/,/^(/s/first next before sx/first next before seen/' ZaxHead
mutate reduction-path-head-fn '/^(thm ZaxHead$/,/^(/s/bin reduced lam opened/bin reduced isApp opened/' ZaxHead
mutate reduction-path-head-output '/^(thm ZaxHead$/,/^(/s/(KzSeen view H z) doneH/(KzSeen view S z) doneH/' ZaxHead
mutate reduction-path-head-child '/^(thm ZaxHead$/,/^(/s/path result) funMark/path result) first/' ZaxHead
mutate reduction-path-physical-heap '/^(thm ZaxPhysical$/,/^(/s/slot actual origin L ptr/slot bare origin L ptr/' ZaxPhysical
mutate reduction-path-physical-return '/^(thm ZaxPhysical$/,/^(/s/local paired sim guard/local paired sim plain/' ZaxPhysical
mutate reduction-path-physical-layout '/^(thm ZaxPhysical$/,/^(/s/lo stride headFrame loads/lo stride frame loads/' ZaxPhysical
mutate reduction-path-physical-open '/^(thm ZaxPhysical$/,/^(/s/source loads nodes returned/source loads nodes physical/' ZaxPhysical
mutate reduction-path-physical-cache '/^(thm ZaxPhysical$/,/^(/s/kids effect write access index classes/kids effect write access classes index/' ZaxPhysical
mutate reduction-path-recursive-head '/^(thm ZaxRecursive$/,/^(/s/lo tree head hot word idx addr len pick source/lo tree hot head word idx addr len pick source/' ZaxRecursive
mutate reduction-path-recursive-load '/^(thm ZaxRecursive$/,/^(/s/loads kids nodes returned post/kids loads nodes returned post/' ZaxRecursive
mutate reduction-path-recursive-data '/^(thm ZaxRecursive$/,/^(/s/parsed data facts/parsed openings facts/' ZaxRecursive
mutate reduction-path-recursive-guard '/^(thm ZaxRecursive$/,/^(/s/init frame blank quiet shape layout/init frame blank quiet shape free/' ZaxRecursive
mutate reduction-path-recursive-quote '/^(thm ZaxRecursive$/,/^(/s/run rank constants qx qt/run rank constants qt qx/' ZaxRecursive
mutate history-path-sentinel-row '/^(thm ZayNonzero$/,/^(/s/McKeyKeep A B prefix McZero/McKeyKeep A B prefix root/' ZayNonzero
mutate history-path-sentinel-parse '/^(thm ZayNonzero$/,/^(/s/ZakPrior A B prep/ZakPrior B A prep/' ZayNonzero
mutate history-path-sentinel-boot '/^(thm ZayNonzero$/,/^(/s/view slot origin max dc dn data/view slot S max dc dn data/' ZayNonzero
mutate history-path-room-next '/^(thm ZayRoom$/,/^(/s/ZhEnd at Pk1 stride/ZhEnd at BiZ stride/' ZayRoom
mutate history-path-room-stride '/^(thm ZayRoom$/,/^(/s/JfBases at IaEight Pk2 n/JfBases at IaEight Pk1 n/' ZayRoom
mutate history-path-range-index '/^(thm ZayRange$/,/^(/s/layout root/layout McZero/' ZayRange
mutate history-path-range-upper '/^(thm ZayRange$/,/^(/s/range j (BiTrans/range Pk11 (BiTrans/' ZayRange
mutate history-path-tag-local '/^(thm ZayDecode$/,/^(/s/JwInject word idx Pk3 j/JwInject word idx Pk2 j/' ZayDecode
mutate history-path-tag-sort '/^(thm ZayDecode$/,/^(/s/below HxSort/below Pk2/' ZayDecode
mutate history-path-tag-pi '/^(thm ZayDecode$/,/^(/s/above Pk8 pi/above Pk9 pi/' ZayDecode
mutate history-path-tag-let '/^(thm ZayDecode$/,/^(/s/above Pk11 (BiNext/above Pk10 (BiNext/' ZayDecode
mutate history-path-tags-parse '/^(thm ZaySeparate$/,/^(/s/origin S root/S origin root/' ZaySeparate
mutate history-path-tags-guard '/^(thm ZaySeparate$/,/^(/s/addr view lo S root/addr view lo origin root/' ZaySeparate
mutate history-path-write-column '/^(thm ZayWrite$/,/^(/s/(let q (FxFive a)/(let q (FsSix a)/' ZayWrite
mutate history-path-write-length '/^(thm ZayWrite$/,/^(/s/(lengths h ready)/(lengths origin ready)/' ZayWrite
mutate history-path-write-index '/^(thm ZayWrite$/,/^(/s/(natural t) bound fits/(natural v) bound fits/' ZayWrite
mutate history-path-write-exit '/^(thm ZayWrite$/,/^(/s/yes (R G BiZ v)/yes (R h BiZ v)/' ZayWrite
mutate history-path-write-value '/^(thm ZayWrite$/,/^(/s/(McLive (view h) v) syntax value/(McLive (view h) v) syntax seen/' ZayWrite
mutate history-path-save-key '/^(thm ZaySave$/,/^(/s/ZavKeep view S H root/ZavKeep view S H v/' ZaySave
mutate history-path-save-state '/^(thm ZaySave$/,/^(/s/pick P root v H c E r w/pick P root v S c E r w/' ZaySave
mutate history-path-local-guard '/^(thm ZayLocal$/,/^(/s/word If12/word HxSort/' ZayLocal
mutate history-path-local-field '/^(thm ZayLocal$/,/^(/s/(idx t) y)/(idx t) x)/' ZayLocal
mutate history-path-local-history '/^(thm ZayLocal$/,/^(/s/start active save entry/start seen save entry/' ZayLocal
mutate history-path-sort-successor '/^(thm ZaySort$/,/^(/s/(word (BiS (idx x)))/(word (idx x))/' ZaySort
mutate history-path-sort-preserve '/^(thm ZaySort$/,/^(/s/plain tag next zero other/plain tag zero next other/' ZaySort
mutate history-path-sort-return '/^(thm ZaySort$/,/^(/s/returned tag next zero S mid H c v/returned tag next zero S mid H c root/' ZaySort
mutate history-path-hit-budget '/^(thm ZayHit$/,/^(/s/depth dispatch S budget E r w/depth dispatch S r E budget w/' ZayHit
mutate history-path-hit-cache '/^(thm ZayHit$/,/^(/s/ZadExit P S mid m/ZadExit P S mid root/' ZayHit
mutate history-path-read-depth '/^(thm ZayReadSort$/,/^(/s/keep t BiZ A j B l u/keep t Pk1 A j B l u/' ZayReadSort
mutate history-path-read-heap '/^(thm ZayReadSort$/,/^(/s/post t BiZ A j B l u/post t BiZ S j B l u/' ZayReadSort
mutate history-path-read-prefix '/^(thm ZayReadSort$/,/^(/s/McPrefixes (view S) (view A) (view B)/McPrefixes (view S) (view B) (view A)/' ZayReadSort
mutate history-path-along-domain '/^(thm ZayAlong$/,/^(/s/keep x S mid A j ty/keep y S mid A j ty/' ZayAlong
mutate history-path-along-fresh '/^(thm ZayAlong$/,/^(/s/extend (word Pk3) x B l C m a/extend (word Pk3) y B l C m a/' ZayAlong
mutate history-path-along-open '/^(thm ZayAlong$/,/^(/s/y a opens C m N n z/a y opens C m N n z/' ZayAlong
mutate history-path-along-body '/^(thm ZayAlong$/,/^(/s/keep z N n F b t okN sz body pN/keep z N n F b t okN sz body pC/' ZayAlong
mutate history-path-resume-open '/^(thm ZayResume$/,/^(/s/opens y x BiZ BiZ/opens x y BiZ BiZ/' ZayResume
mutate history-path-resume-carry '/^(thm ZayResume$/,/^(/s/ZasCarry view H L t/ZasCarry view F L t/' ZayResume
mutate history-path-resume-value '/^(thm ZayResume$/,/^(/s/write L t w safe/write L w t safe/' ZayResume
mutate history-path-head-hit '/^(thm ZayHead$/,/^(/s/ZadExit P S mid memo/ZadExit P S mid t/' ZayHead
mutate history-path-head-let '/^(thm ZayHead$/,/^(/s/node P t y x S mid/node P t x y S mid/' ZayHead
mutate history-path-head-beta '/^(thm ZayHead$/,/^(/s/below x (BiS d) S mid F q f/below x (BiS d) S b F q f/' ZayHead
mutate history-path-head-leaf '/^(thm ZayHead$/,/^(/s/write S t t start/write S t v start/' ZayHead
mutate history-path-pi-entry '/^(thm ZayPi$/,/^(/s/opened body entry (P E)/opened body start (P E)/' ZayPi
mutate history-path-pi-read '/^(thm ZayPi$/,/^(/s/level2 sf kind2 histF/level2 sf kind2 entry/' ZayPi
mutate history-path-pi-first '/^(thm ZayPi$/,/^(/s/yes test (finish level)/yes test (finish level2)/' ZayPi
mutate history-path-pi-second '/^(thm ZayPi$/,/^(/s/no (Not test) (finish level2)/no (Not test) (finish level)/' ZayPi
mutate history-path-pi-event '/^(thm ZayPi$/,/^(/s/issue histG/issue histF/' ZayPi
mutate history-path-pi-exit '/^(thm ZayPi$/,/^(/s/exit (make u G q)/exit (make u G b)/' ZayPi
mutate history-path-pi-store '/^(thm ZayPi$/,/^(/s/root v S H c E r w/root v S G q E r w/' ZayPi
mutate history-path-lam-entry '/^(thm ZayLam$/,/^(/s/opened body entry (P E)/opened body start (P E)/' ZayLam
mutate history-path-lam-tag '/^(thm ZayLam$/,/^(/s/ZavPi word (word Pk3) eq/ZavLam word (word Pk3) eq/' ZayLam
mutate history-path-lam-local '/^(thm ZayLam$/,/^(/s/keep t a BiZ Pk1/keep t x BiZ Pk1/' ZayLam
mutate history-path-lam-close '/^(thm ZayLam$/,/^(/s/J q u closed histF/J q u closed entry/' ZayLam
mutate history-path-lam-event '/^(thm ZayLam$/,/^(/s/product histJ/product histF/' ZayLam
mutate history-path-lam-product '/^(thm ZayLam$/,/^(/s/plain (word Pk8) x u/plain (word Pk8) x t/' ZayLam
mutate history-path-lam-store '/^(thm ZayLam$/,/^(/s/root v S H c E r w/root v S J q E r w/' ZayLam
mutate history-path-length-capacity '/^(thm ZayLength$/,/^(/s/(BiTrans cap limit max small ceiling)/(BiTrans cap limit max ceiling small)/' ZayLength
mutate history-path-length-source '/^(thm ZayLength$/,/^(/s/(memory F G both)/(memory G F both)/' ZayLength
mutate history-path-length-order '/^(thm ZayLength$/,/^(/s/BiSym (len G) l (project G)/BiSym (len G) l (project F)/' ZayLength
mutate history-path-cases-root '/^(thm ZayCases$/,/^(/s/kids S root start seen/kids S x start seen/' ZayCases
mutate history-path-cases-local '/^(thm ZayCases$/,/^(/s/locals root depth S mid E r w/locals root depth E mid S r w/' ZayCases
mutate history-path-cases-sort '/^(thm ZayCases$/,/^(/s/(word HxSort)))/(word Pk2)))/' ZayCases
mutate history-path-cases-children '/^(thm ZayCases$/,/^(/s/infer head root depth x y k S mid/infer head root depth y x k S mid/' ZayCases
mutate history-path-cases-product '/^(thm ZayCases$/,/^(/s/ready nodes returned read tracked/ready nodes returned read tags/' ZayCases
mutate history-path-cases-entry '/^(thm ZayCases$/,/^(/s/seen entry act/seen start act/' ZayCases
mutate history-path-run-depth '/^(thm ZayRun$/,/^(/s/heaps (BiS depth)/heaps depth/' ZayRun
mutate history-path-run-guard '/^(thm ZayRun$/,/^(/s/start seen entry branch/start seen start branch/' ZayRun
mutate history-path-run-fresh '/^(thm ZayRun$/,/^(/s/create extend opens/create opens extend/' ZayRun
mutate history-path-run-hit '/^(thm ZayRun$/,/^(/s/nat present run entry/nat present run start/' ZayRun
mutate history-path-run-exit '/^(thm ZayRun$/,/^(/s/S budget E r w nat run/S r E budget w nat run/' ZayRun
mutate history-path-history-origin '/^(thm ZayHistory$/,/^(/s/origin S back entry/origin E back entry/' ZayHistory
mutate history-path-history-sentinel '/^(thm ZayHistory$/,/^(/s/empty zero blank boot parsed/empty zero blank boot initial/' ZayHistory
mutate history-path-history-fresh '/^(thm ZayHistory$/,/^(/s/tags extend opens run/tags opens extend run/' ZayHistory
mutate history-path-history-level '/^(thm ZayHistory$/,/^(/s/P word idx addr len source localLeaf plainNode/P word idx addr len source tags plainNode/' ZayHistory
mutate history-path-history-read '/^(thm ZayHistory$/,/^(/s/strong opens headWrite/strong opens write/' ZayHistory
mutate history-path-history-body '/^(thm ZayHistory$/,/^(/s/initial visibleRoot call entry/initial visibleRoot call initial/' ZayHistory
mutate history-path-recursive-derivation '/^(thm ZayRecursive$/,/^(/s/start seen nat parsed run/start seen nat parsed marked/' ZayRecursive
mutate history-path-recursive-history '/^(thm ZayRecursive$/,/^(/s/start finish seen nat/start start seen nat/' ZayRecursive
mutate history-path-recursive-source '/^(thm ZayRecursive$/,/^(/s/code root depth S budget E r w/code root depth E budget S r w/' ZayRecursive
mutate history-path-recursive-budgets '/^(thm ZayRecursive$/,/^(/s/code root depth S budget E r w/code root depth S r E budget w/' ZayRecursive
mutate history-path-recursive-quote '/^(thm ZayRecursive$/,/^(/s/run rank constants qx qt/run rank constants qt qx/' ZayRecursive
mutate parse-path-empty-index '/^(thm ZazEmpty$/,/^(/s/let cell (FbAt ptr origin j)/let cell (FbAt ptr origin L)/' ZazEmpty
mutate parse-path-empty-sizes '/^(thm ZazEmpty$/,/^(/s/IaBoth inj sep L max bc bn B/IaBoth inj sep L max bn bc B/' ZazEmpty
mutate parse-path-empty-count '/^(thm ZazEmpty$/,/^(/s/BiSym bn L count/BiSym L bn count/' ZazEmpty
mutate parse-path-empty-head '/^(thm ZazEmpty$/,/^(/s/heads j (BiSym/heads slot (BiSym/' ZazEmpty
mutate parse-path-empty-array '/^(thm ZazEmpty$/,/^(/s/IaClear L max bc bn B word/IaClear L max bc bn D word/' ZazEmpty
mutate parse-path-empty-fill '/^(thm ZazEmpty$/,/^(/s/word buckets zero j bound/word data zero j bound/' ZazEmpty
mutate parse-path-width-init '/^(thm ZazWidth$/,/^(/s/IaBoth inj sep L max bc bn B/IaBoth inj sep L max dc dn D/' ZazWidth
mutate parse-path-width-count '/^(thm ZazWidth$/,/^(/s/(buckets goal/(data goal/' ZazWidth
mutate parse-path-width-capacity '/^(thm ZazWidth$/,/^(/s/BiTrans bn bc max/BiTrans bc bn max/' ZazWidth
mutate parse-path-width-transport '/^(thm ZazWidth$/,/^(/s/BiTrans prim L max wide size/BiTrans prim L max wide limit/' ZazWidth
mutate parse-path-width-end '/^(thm ZazWidth$/,/^(/s/BiUp prim max top/BiUp L max size/' ZazWidth
mutate parse-path-width-index '/^(thm ZazWidth$/,/^(/s/(range j (BiTrans/(range prim (BiTrans/' ZazWidth
mutate parse-path-lift-input-view '/^(thm ZazLift$/,/^(/s/copyA (view F)/copyA (view G)/' ZazLift
mutate parse-path-lift-input-frame '/^(thm ZazLift$/,/^(/s/right (data F G) (ZuOn live F G)/right (data G F) (ZuOn live F G)/' ZazLift
mutate parse-path-lift-input-cell '/^(thm ZazLift$/,/^(/s/fg (ptr j) (held j hit)/fg (ptr L) (held j hit)/' ZazLift
mutate parse-path-lift-budgets '/^(thm ZazLift$/,/^(/s/step k x y G b U c w/step k x y G c U b w/' ZazLift
mutate parse-path-lift-output-frame '/^(thm ZazLift$/,/^(/s/right (data H U) (ZuOn live H U) after/right (data H U) (ZuOn live H U) before/' ZazLift
mutate parse-path-lift-output-cell '/^(thm ZazLift$/,/^(/s/hu (ptr j) (held j hit)/fg (ptr j) (held j hit)/' ZazLift
mutate parse-path-lift-output-direction '/^(thm ZazLift$/,/^(/s/McBack (H (ptr j)) (U (ptr j))/McBack (U (ptr j)) (H (ptr j))/' ZazLift
mutate parse-path-lift-output-view '/^(thm ZazLift$/,/^(/s/copyB (view U)/copyB (view H)/' ZazLift
mutate parse-path-copy-identity-index '/^(thm ZazIdentity$/,/^(/s/RwId (D j)/RwId (D L)/' ZazIdentity
mutate parse-path-copy-chain-middle '/^(thm ZazCopy$/,/^(/s/(D j) (E j) (F j)/(D j) (D j) (F j)/' ZazCopy
mutate parse-path-copy-chain-source '/^(thm ZazCopy$/,/^(/s/(de j inside) (ef j inside)/(ef j inside) (de j inside)/' ZazCopy
mutate parse-path-copy-store-slot '/^(thm ZazStore$/,/^(/s/after h bound/after L bound/' ZazStore
mutate parse-path-copy-store-other '/^(thm ZazStore$/,/^(/s/rest j inside other/rest h bound other/' ZazStore
mutate parse-path-copy-store-before '/^(thm ZazStore$/,/^(/s/before j inside/before h bound/' ZazStore
mutate parse-path-copy-scan-entry '/^(thm ZazNonempty$/,/^(/s/scan (fn i MsWord j MsWord (nz i))/scan (fn i MsWord j MsWord (nz j))/' ZazNonempty
mutate parse-path-copy-scan-next '/^(thm ZazNonempty$/,/^(/s/(BiS (FsSix (idx i)))/(FsSix (idx i))/' ZazNonempty
mutate parse-path-log-transfer-output '/^(thm ZazTransfer$/,/^(/s/full T (ZazCopy/full E (ZazCopy/' ZazTransfer
mutate parse-path-log-transfer-chain '/^(thm ZazTransfer$/,/^(/s/ZazCopy B L E T copy target/ZazCopy B L E T target copy/' ZazTransfer
mutate parse-path-log-move-initial '/^(thm ZazMove$/,/^(/s/ZazCopy D L B E same copy/ZazCopy D L E B same copy/' ZazMove
mutate parse-path-log-move-later '/^(thm ZazMove$/,/^(/s/ZazTransfer L log S B E copy after/ZazTransfer L log S E B copy after/' ZazMove
mutate parse-path-log-hit-slot '/^(thm ZazHit$/,/^(/s/nz (same h bound/nz (same L bound/' ZazHit
mutate parse-path-log-hit-empty '/^(thm ZazHit$/,/^(/s/fn x MsWord (McWordEq x McZero)/fn x MsWord (McWordEq x (B h))/' ZazHit
mutate parse-path-log-before-initial '/^(thm ZazBefore$/,/^(/s/initial P (take D)/initial P (take B)/' ZazBefore
mutate parse-path-log-before-full '/^(thm ZazBefore$/,/^(/s/ZazIdentity B L/ZazIdentity D L/' ZazBefore
mutate parse-path-step-begin-prefix '/^(thm ZazBegin$/,/^(/s/inl (And (log A D)/inr (And (log A D)/' ZazBegin
mutate parse-path-step-begin-extent '/^(thm ZazBegin$/,/^(/s/ZazIdentity D L/ZazIdentity D BiZ/' ZazBegin
mutate parse-path-step-append-prior '/^(thm ZazAppend$/,/^(/s/add S V F T h n/add S V B T h n/' ZazAppend
mutate parse-path-step-append-link '/^(thm ZazAppend$/,/^(/s/McBack (F h) (B h)/McBack (B h) (F h)/' ZazAppend
mutate parse-path-step-append-order '/^(thm ZazAppend$/,/^(/s/h n k x y l f (prior/h n k y x l f (prior/' ZazAppend
mutate parse-path-step-append-store '/^(thm ZazAppend$/,/^(/s/ZazStore F B L h (FvAddr word at n) G T/ZazStore F B L h (FvAddr word at n) T G/' ZazAppend
mutate parse-path-step-hit-index '/^(thm ZazStep$/,/^(/s/ZazHit L D log S B h/ZazHit L D log S B i/' ZazStep
mutate parse-path-step-hit-bucket '/^(thm ZazStep$/,/^(/s/ZazNonempty (raw S) idx k x y (B h)/ZazNonempty (raw S) idx k x y (D h)/' ZazStep
mutate parse-path-step-miss-heap '/^(thm ZazStep$/,/^(/s/A D S V B G h n k/A D S U B G h n k/' ZazStep
mutate parse-path-step-miss-fields '/^(thm ZazStep$/,/^(/s/h n k x y l f/h n k x y f l/' ZazStep
mutate parse-path-step-node-tag '/^(thm ZazNode$/,/^(/s/back k (fn t MsWord/back x (fn t MsWord/' ZazNode
mutate parse-path-step-node-budget '/^(thm ZazNode$/,/^(/s/observed i x y F b H c w/observed i x y F c H b w/' ZazNode
mutate parse-path-step-node-initial '/^(thm ZazNode$/,/^(/s/bound (initial h bound)/bound (initial i bound)/' ZazNode
mutate parse-path-step-node-result '/^(thm ZazNode$/,/^(/s/D h i x y S B w U E/D h i x y S B w S E/' ZazNode
mutate parse-path-tags-decode '/^(thm ZazDifferent$/,/^(/s/JwInject word idx i j/JwInject word idx j i/' ZazDifferent
mutate parse-path-tags-bound '/^(thm ZazDifferent$/,/^(/s/(range i lower)/(range i upper)/' ZazDifferent
mutate parse-path-tags-early '/^(thm ZazLeaf$/,/^(/s/early HxSort/early Pk2/' ZazLeaf
mutate parse-path-tags-nat '/^(thm ZazLeaf$/,/^(/s/later Pk4/later Pk3/' ZazLeaf
mutate parse-path-tags-high '/^(thm ZazLeaf$/,/^(/s/later Pk7/later Pk8/' ZazLeaf
mutate parse-path-tags-prim '/^(thm ZazLeaf$/,/^(/s/let prim (BiS (BiS Pk11))/let prim (BiS Pk11)/' ZazLeaf
mutate parse-path-tags-reverse '/^(thm ZazLeaf$/,/^(/s/McBack (word prim) (word i) eq/McBack (word i) (word prim) eq/' ZazLeaf
mutate parse-path-tags-bind '/^(thm ZazFork$/,/^(/s/BiS (shift Pk8/BiStay (shift Pk8/' ZazFork
mutate parse-path-tags-lam '/^(thm ZazFork$/,/^(/s/ZavLam word (word Pk9)/ZavPi word (word Pk9)/' ZazFork
mutate parse-path-tags-app '/^(thm ZazFork$/,/^(/s/BiStay flat/BiS flat/' ZazFork
mutate parse-path-tags-let '/^(thm ZazFork$/,/^(/s/diff Pk10 Pk11/diff Pk11 Pk10/' ZazFork
mutate parse-path-guard-atom-tag '/^(thm ZazAtomic$/,/^(/s/ZazLeaf inj sep word idx j range tag/ZazLeaf inj sep word idx Pk3 range tag/' ZazAtomic
mutate parse-path-guard-atom-scalar '/^(thm ZazAtomic$/,/^(/s/atoms j x tag goal/atoms j McZero tag goal/' ZazAtomic
mutate parse-path-guard-atom-left '/^(thm ZazAtomic$/,/^(/s/McBack (McL row) McZero l/McBack (McL row) McZero r/' ZazAtomic
mutate parse-path-guard-atom-local '/^(thm ZazAtomic$/,/^(/s/diff (McBack k (word Pk3) eq)/diff eq/' ZazAtomic
mutate parse-path-guard-atom-call '/^(thm ZazAtomic$/,/^(/s/use ready syntax older inputs run/use ready syntax inputs older run/' ZazAtomic
mutate parse-path-guard-branch-fields '/^(thm ZazBinary$/,/^(/s/branches j x y tag goal/branches j y x tag goal/' ZazBinary
mutate parse-path-guard-branch-left '/^(thm ZazBinary$/,/^(/s/x l present lx/x l present live/' ZazBinary
mutate parse-path-guard-branch-right '/^(thm ZazBinary$/,/^(/s/y r present ly/y r present lx/' ZazBinary
mutate parse-path-guard-branch-depth '/^(thm ZazBinary$/,/^(/s/branch s binary flat lx ly/branch BiS binary flat lx ly/' ZazBinary
mutate parse-path-guard-branch-children '/^(thm ZazBinary$/,/^(/s/branch s binary flat lx ly/branch s binary flat ly lx/' ZazBinary
mutate parse-path-state-begin-length '/^(thm ZazInitial$/,/^(/s/ZazBegin raw key word idx at L A D/ZazBegin raw key word idx at slot A D/' ZazInitial
mutate parse-path-state-begin-counter '/^(thm ZazInitial$/,/^(/s/first scalar live/first live scalar/' ZazInitial
mutate parse-path-state-step-input '/^(thm ZazIssue$/,/^(/s/record k x y F b H c w made ready/record k y x F b H c w made ready/' ZazIssue
mutate parse-path-state-step-budget '/^(thm ZazIssue$/,/^(/s/events k x y other F b H c w/events k x y other F c H b w/' ZazIssue
mutate parse-path-state-step-counter '/^(thm ZazIssue$/,/^(/s/RwTrans (H slot) (F slot)/RwTrans (F slot) (H slot)/' ZazIssue
mutate parse-path-state-step-sentinel '/^(thm ZazIssue$/,/^(/s/McKeep A B prefix McZero live/McKeep A B prefix w live/' ZazIssue
mutate parse-path-state-step-row '/^(thm ZazIssue$/,/^(/s/rows k x y F b H c w made/rows k x y F b H c x made/' ZazIssue
mutate parse-path-state-step-table '/^(thm ZazIssue$/,/^(/s/full E (ZazIdentity E L)/full D (ZazIdentity D L)/' ZazIssue
mutate parse-path-tree-base '/^(thm ZazRun$/,/^(/s/actual j x F b H c w/actual j McZero F b H c w/' ZazRun
mutate parse-path-tree-leaf-output '/^(thm ZazRun$/,/^(/s/issue (word j) x McZero F b H c w/issue (word j) x McZero F b H c x/' ZazRun
mutate parse-path-tree-children '/^(thm ZazRun$/,/^(/s/second a goal/second start goal/' ZazRun
mutate parse-path-tree-heap '/^(thm ZazRun$/,/^(/s/guard B d goal/guard A a goal/' ZazRun
mutate parse-path-tree-arguments '/^(thm ZazRun$/,/^(/s/actual j x y B n H c w/actual j y x B n H c w/' ZazRun
mutate parse-path-tree-prefix '/^(thm ZazRun$/,/^(/s/McKeep (view A) (view B) ab x/McKeep (view A) (view B) ab y/' ZazRun
mutate parse-path-tree-save '/^(thm ZazRun$/,/^(/s/issue (word j) x y B n H c w/issue (word j) x y B m H c w/' ZazRun
mutate parse-path-tree-log '/^(thm ZazRun$/,/^(/s/hw last/hw rightLog/' ZazRun
mutate parse-path-build-atom-tag '/^(thm ZazEmit$/,/^(/s/emit j x F b/emit Pk3 x F b/' ZazEmit
mutate parse-path-build-atom-value '/^(thm ZazEmit$/,/^(/s/emit j x F b/emit j McZero F b/' ZazEmit
mutate parse-path-build-atom-exit '/^(thm ZazEmit$/,/^(/s/H c w atom run/F c w atom run/' ZazEmit
mutate parse-path-build-atom-budget '/^(thm ZazEmit$/,/^(/s/H c w atom run/H b w atom run/' ZazEmit
mutate parse-path-build-branch-input '/^(thm ZazCombine$/,/^(/s/combine j F b A/combine j A b A/' ZazCombine
mutate parse-path-build-branch-budget '/^(thm ZazCombine$/,/^(/s/F b A m x B n y H/F b A b x B n y H/' ZazCombine
mutate parse-path-build-branch-child '/^(thm ZazCombine$/,/^(/s/B n y H c w branch/B n x H c w branch/' ZazCombine
mutate parse-path-build-branch-order '/^(thm ZazCombine$/,/^(/s/(first R emit combine) (second R emit combine)/(second R emit combine) (first R emit combine)/' ZazCombine
mutate parse-path-build-branch-output '/^(thm ZazCombine$/,/^(/s/H c w branch/H c y branch/' ZazCombine
mutate parse-path-clear-counter '/^(thm ZazClear$/,/^(/s/(let n (idx (S slot))/(let n (idx root)/' ZazClear
mutate parse-path-clear-reset '/^(thm ZazClear$/,/^(/s/(McBack (S slot) McZero reset)/reset/' ZazClear
mutate parse-path-clear-bound '/^(thm ZazClear$/,/^(/s/n free start nat rows root seen/n free start nat rows value seen/' ZazClear
mutate parse-path-clear-order '/^(thm ZazClear$/,/^(/s/BiDown inj (idx value) n bound/BiDown inj n (idx value) bound/' ZazClear
mutate parse-path-clear-word '/^(thm ZazClear$/,/^(/s/(back value)/(back root)/' ZazClear
mutate parse-path-gate-location '/^(thm ZazGate$/,/^(/s/same slot active/same q active/' ZazGate
mutate parse-path-gate-history '/^(thm ZazGate$/,/^(/s/quote (view G) n traceG/quote (view S) n traceG/' ZazGate
mutate parse-path-gate-clock '/^(thm ZazGate$/,/^(/s/(let n (idx (G slot))/(let n (idx (S slot))/' ZazGate
mutate parse-path-gate-reset '/^(thm ZazGate$/,/^(/s/inv resetG rootG ready/inv reset rootG ready/' ZazGate
mutate parse-path-gate-bounds '/^(thm ZazGate$/,/^(/s/(BiEarlier q j (len G)/(BiEarlier q j (len S)/' ZazGate
mutate parse-path-gate-copy '/^(thm ZazGate$/,/^(/s/reads S G together goal/reads G S together goal/' ZazGate
mutate parse-path-gate-transfer '/^(thm ZazGate$/,/^(/s/(copy q bound) clearG/(copy j fits) clearG/' ZazGate
mutate parse-path-observed-convert '/^(thm ZazObserved$/,/^(/s/pick max limit alpha beta cutoff big bound back/pick max limit beta alpha cutoff big bound back/' ZazObserved
mutate parse-path-observed-capacity '/^(thm ZazObserved$/,/^(/s/origin addr rows capacity slot bare/origin addr capacity rows slot bare/' ZazObserved
mutate parse-path-observed-bucket '/^(thm ZazObserved$/,/^(/s/beta L ptr pick mux count slice/beta slot ptr pick mux count slice/' ZazObserved
mutate parse-path-observed-fields '/^(thm ZazObserved$/,/^(/s/project i x y F j G m v call/project i y x F j G m v call/' ZazObserved
mutate parse-path-observed-heap '/^(thm ZazObserved$/,/^(/s/calls i x y F j G m v/calls i x y G j F m v/' ZazObserved
mutate parse-path-observed-budget '/^(thm ZazObserved$/,/^(/s/project i x y F j G m v call/project i x y F m G j v call/' ZazObserved
mutate parse-path-slot-counter '/^(thm ZazSlot$/,/^(/s/link slot active/link L active/' ZazSlot
mutate parse-path-slot-frame '/^(thm ZazSlot$/,/^(/s/stride frame expand apart separate/stride frame expand separate apart/' ZazSlot
mutate parse-path-slot-simulation '/^(thm ZazSlot$/,/^(/s/state actual bare$/state bare actual/' ZazSlot
mutate parse-path-slot-input '/^(thm ZazSlot$/,/^(/s/paired F entry eq/paired H entry eq/' ZazSlot
mutate parse-path-slot-budgets '/^(thm ZazSlot$/,/^(/s/sim k x y F b H c w/sim k x y F c H b w/' ZazSlot
mutate parse-path-slot-logical '/^(thm ZazSlot$/,/^(/s/kept k x y G b U c w/kept k x y F b H c w/' ZazSlot
mutate parse-path-slot-exit '/^(thm ZazSlot$/,/^(/s/read H U after/read F G before/' ZazSlot
mutate parse-path-slot-direction '/^(thm ZazSlot$/,/^(/s/McBack (F slot) (U slot)/McBack (U slot) (F slot)/' ZazSlot
mutate parse-path-entry-projection '/^(thm ZazEntry$/,/^(/s/ZazNode raw key word idx at L ptr view hi slot bare/ZazNode raw key word idx at L ptr view lo slot actual/' ZazEntry
mutate parse-path-entry-copy '/^(thm ZazEntry$/,/^(/s/heads (ZazMove L D log) (ZazTransfer L log)/heads (ZazTransfer L log) (ZazMove L D log)/' ZazEntry
mutate parse-path-entry-source '/^(thm ZazEntry$/,/^(/s/log source events physical returned/log target events physical returned/' ZazEntry
mutate parse-path-entry-guard '/^(thm ZazEntry$/,/^(/s/events physical returned counters record/events physical returned cells record/' ZazEntry
mutate parse-path-entry-start '/^(thm ZazEntry$/,/^(/s/ZadStart key word idx addr len view max pick slot actual origin/ZadStart key word idx addr len view max pick slot actual S/' ZazEntry
mutate parse-path-entry-range '/^(thm ZazEntry$/,/^(/s/L ptr origin wide count boot range/L ptr origin wide count boot bound/' ZazEntry
mutate parse-path-entry-budget '/^(thm ZazEntry$/,/^(/s/origin before S budget root parse initial/origin budget S before root parse initial/' ZazEntry
mutate parse-path-entry-exit '/^(thm ZazEntry$/,/^(/s/take history seen reset parsed/take history seen reset ready/' ZazEntry
mutate parse-path-recursive-parse '/^(thm ZazRecursive$/,/^(/s/origin root before S budget/origin root budget S before/' ZazRecursive
mutate parse-path-recursive-guard '/^(thm ZazRecursive$/,/^(/s/frame blank quiet wide fields parse goal/frame blank quiet wide fields marked goal/' ZazRecursive
mutate parse-path-recursive-index '/^(thm ZazRecursive$/,/^(/s/reached S start goal/reached E start goal/' ZazRecursive
mutate parse-path-recursive-origin '/^(thm ZazRecursive$/,/^(/s/code S slot root stride/code origin slot root stride/' ZazRecursive
mutate parse-path-recursive-clear '/^(thm ZazRecursive$/,/^(/s/trace seen active zero empty reset/trace seen active zero empty empty/' ZazRecursive
mutate parse-path-recursive-infer '/^(thm ZazRecursive$/,/^(/s/facts marked run rank/facts run marked rank/' ZazRecursive
mutate parse-path-recursive-quote '/^(thm ZazRecursive$/,/^(/s/constants qx qt/constants qt qx/' ZazRecursive
mutate telescope-path-traverse-edit '/^(thm ZbaTraverse$/,/^(/s/blank k x y F b H c w/blank k y x F b H c w/' ZbaTraverse
mutate telescope-path-traverse-budget '/^(thm ZbaTraverse$/,/^(/s/plain k x y other F b H c w/plain k x y other F c H b w/' ZbaTraverse
mutate telescope-path-traverse-return '/^(thm ZbaTraverse$/,/^(/s/returned k x y F b H c w/returned k x y F b H c x/' ZbaTraverse
mutate telescope-path-traverse-prefix '/^(thm ZbaTraverse$/,/^(/s/McOld X Y grow/McOld Y X grow/' ZbaTraverse
mutate telescope-path-traverse-atom-zero '/^(thm ZbaTraverse$/,/^(/s/zero F safe/zero H safe/' ZbaTraverse
mutate telescope-path-traverse-atom-value '/^(thm ZbaTraverse$/,/^(/s/issue (word j) x McZero/issue (word j) McZero x/' ZbaTraverse
mutate telescope-path-traverse-first '/^(thm ZbaTraverse$/,/^(/s/first start goal/first past goal/' ZbaTraverse
mutate telescope-path-traverse-second '/^(thm ZbaTraverse$/,/^(/s/second a goal/second start goal/' ZbaTraverse
mutate telescope-path-traverse-children '/^(thm ZbaTraverse$/,/^(/s/ab x (alive A x ax)/ab x (alive B y by)/' ZbaTraverse
mutate telescope-path-traverse-branch-zero '/^(thm ZbaTraverse$/,/^(/s/zero B safe/zero A safe/' ZbaTraverse
mutate telescope-path-traverse-join '/^(thm ZbaTraverse$/,/^(/s/(view B) fa ab/(view B) ab fa/' ZbaTraverse
mutate telescope-path-traverse-parent '/^(thm ZbaTraverse$/,/^(/s/other made d)/other made a)/' ZbaTraverse
mutate telescope-path-telescope-parse-budget '/^(thm ZbaTelescopeStep$/,/^(/s/parse F b S m t/parse F m S b t/' ZbaTelescopeStep
mutate telescope-path-telescope-entry '/^(thm ZbaTelescopeStep$/,/^(/s/reached S pS/reached F past/' ZbaTelescopeStep
mutate telescope-path-telescope-synth-input '/^(thm ZbaTelescopeStep$/,/^(/s/heaps t S m E r w/heaps w S m E r w/' ZbaTelescopeStep
mutate telescope-path-telescope-synth-budget '/^(thm ZbaTelescopeStep$/,/^(/s/keep t S m E r w/keep t S b E r w/' ZbaTelescopeStep
mutate telescope-path-telescope-sort-value '/^(thm ZbaTelescopeStep$/,/^(/s/read S w E r H c level/read S t E r H c level/' ZbaTelescopeStep
mutate telescope-path-telescope-sort-guard '/^(thm ZbaTelescopeStep$/,/^(/s/done sorted pE goal/done sorted pS goal/' ZbaTelescopeStep
mutate telescope-path-telescope-returned '/^(thm ZbaTelescopeStep$/,/^(/s/ZavKeep view S H t sh root/ZavKeep view S H w sh root/' ZbaTelescopeStep
mutate telescope-path-telescope-prefix '/^(thm ZbaTelescopeStep$/,/^(/s/McPrefixes (view F) (view S) (view H)/McPrefixes (view F) (view E) (view H)/' ZbaTelescopeStep
mutate telescope-path-sequence-initial '/^(thm ZbaSequenceNil$/,/^(/s/base (R origin before BiZ)/base (R origin before before)/' ZbaSequenceNil
mutate telescope-path-sequence-input '/^(thm ZbaSequenceExtend$/,/^(/s/extend F b j G m/extend G b j G m/' ZbaSequenceExtend
mutate telescope-path-sequence-budget '/^(thm ZbaSequenceExtend$/,/^(/s/extend F b j G m/extend F m j G b/' ZbaSequenceExtend
mutate telescope-path-sequence-position '/^(thm ZbaSequenceExtend$/,/^(/s/extend F b j G m/extend F b (BiS j) G m/' ZbaSequenceExtend
mutate telescope-path-sequence-call '/^(thm ZbaSequenceRun$/,/^(/s/keep F b G m (rules j)/keep F b G m (rules n)/' ZbaSequenceRun
mutate telescope-path-sequence-empty '/^(thm ZbaSequenceRun$/,/^(/s/PnIdentity (view origin)/PnIdentity (view H)/' ZbaSequenceRun
mutate telescope-path-sequence-prefix '/^(thm ZbaSequenceRun$/,/^(/s/McPrefixes (view origin) (view F) (view G)/McPrefixes (view origin) (view G) (view F)/' ZbaSequenceRun
mutate telescope-path-sequence-newest '/^(thm ZbaSequenceRun$/,/^(/s/(BiSym i j last) (seen G)/last (seen G)/' ZbaSequenceRun
mutate telescope-path-sequence-retain '/^(thm ZbaSequenceRun$/,/^(/s/ZavKeep view F G (rules i)/ZavKeep view F G (rules j)/' ZbaSequenceRun
mutate telescope-path-lookup-count '/^(thm ZbaLookup$/,/^(/s/PtNatural inj sep n nat j bound/PtNatural inj sep j nat n bound/' ZbaLookup
mutate telescope-path-lookup-zero '/^(thm ZbaLookup$/,/^(/s/nonzero (BiSym BiZ j zero)/nonzero zero/' ZbaLookup
mutate telescope-path-lookup-payload '/^(thm ZbaLookup$/,/^(/s/BiPredStep BiZ j positive/BiPredStep BiZ n positive/' ZbaLookup
mutate telescope-path-lookup-upper '/^(thm ZbaLookup$/,/^(/s/fn k BiI (BiLe k n)/fn k BiI (BiLe k j)/' ZbaLookup
mutate telescope-path-lookup-index '/^(thm ZbaLookup$/,/^(/s/give i (BiSym/give j (BiSym/' ZbaLookup
mutate telescope-path-lookup-rule '/^(thm ZbaLookup$/,/^(/s/seen i inside/seen j inside/' ZbaLookup
mutate telescope-path-count-start '/^(thm ZbaCount$/,/^(/s/(BiSelf BiZ)/(BiSelf n)/' ZbaCount
mutate telescope-path-count-step '/^(thm ZbaCount$/,/^(/s/BiNext BiZ j size/BiNext BiZ BiZ size/' ZbaCount
mutate telescope-path-count-rule '/^(thm ZbaCount$/,/^(/s/step F b G m (rules j)/step F b G m (rules n)/' ZbaCount
mutate telescope-path-startup-source '/^(thm ZbaStartup$/,/^(/s/width fields reached sentinel plainNode physical returned/width fields reached sentinel plainNode plain returned/' ZbaStartup
mutate telescope-path-startup-synth-depth '/^(thm ZbaStartup$/,/^(/s/history BiZ (BiSelf BiZ)/history Pk1 (BiSelf BiZ)/' ZbaStartup
mutate telescope-path-startup-sort-budget '/^(thm ZbaStartup$/,/^(/s/(history BiZ (BiSelf BiZ)) sortKeep/(history BiZ (BiSelf BiZ)) (fn S RwAddr w MsWord E RwAddr r BiI H RwAddr c BiI level MsWord (sortKeep S w E c H r level))/' ZbaStartup
mutate telescope-path-startup-sequence-budget '/^(thm ZbaStartup$/,/^(/s/step origin before F b n rules next/step origin b F before n rules next/' ZbaStartup
mutate telescope-path-startup-rule-count '/^(thm ZbaStartup$/,/^(/s/b n rules next initial sequence/b b rules next initial sequence/' ZbaStartup
mutate telescope-path-startup-parse-budget '/^(thm ZbaStartup$/,/^(/s/parse F b S m t runParse past/parse F before S m t runParse past/' ZbaStartup
mutate telescope-path-first-budget '/^(thm ZbaFirst$/,/^(/s/before F b n rules sequence/b F before n rules sequence/' ZbaFirst
mutate telescope-path-first-root '/^(thm ZbaFirst$/,/^(/s/cont S m t parse/cont S m (rules n) parse/' ZbaFirst
mutate telescope-path-first-slot '/^(thm ZbaFirst$/,/^(/s/reached S after Q/reached F after Q/' ZbaFirst
mutate telescope-path-first-handle '/^(thm ZbaFirst$/,/^(/s/last (saved i inside)/last (saved n inside)/' ZbaFirst
mutate telescope-path-first-chain '/^(thm ZbaFirst$/,/^(/s/(view F) (view S) first last/(view S) (view F) first last/' ZbaFirst
mutate telescope-path-first-size '/^(thm ZbaFirst$/,/^(/s/rules current size/rules current count/' ZbaFirst
mutate telescope-path-first-lookup '/^(thm ZbaFirst$/,/^(/s/ZbaLookup inj sep j n view S/ZbaLookup inj sep j n view F/' ZbaFirst
mutate row-path-guard-tag '/^(thm ZatGuard$/,/^(/s/let i (idx k)/let i (idx x)/' ZatGuard
mutate row-path-guard-input '/^(thm ZatGuard$/,/^(/s/frame F ready goal/frame H ready goal/' ZatGuard
mutate row-path-guard-key-view '/^(thm ZatGuard$/,/^(/s/count (FbAt (addr F) F) S stride range data/count (FbAt (addr H) H) S stride range data/' ZatGuard
mutate row-path-guard-call '/^(thm ZatGuard$/,/^(/s/observed i x y F b H c w made goal/observed i y x F b H c w made goal/' ZatGuard
mutate row-path-guard-bucket '/^(thm ZatGuard$/,/^(/s/tables F ready q bound/tables F ready i bound/' ZatGuard
mutate row-path-guard-link '/^(thm ZatGuard$/,/^(/s/let p (D q)/let p (D i)/' ZatGuard
mutate row-path-guard-hit '/^(thm ZatGuard$/,/^(/s/RwNodeHit m key S tag x y p t pre links ptr/RwNodeHit m key S tag x y t p pre links ptr/' ZatGuard
mutate row-path-guard-scan '/^(thm ZatGuard$/,/^(/s/ExSearch raw idx S tag x y p t scan/ExSearch raw idx S tag y x p t scan/' ZatGuard
mutate row-path-guard-insert '/^(thm ZatGuard$/,/^(/s/idx at n S V tag x y l f p insert/idx at n S S tag x y l f p insert/' ZatGuard
mutate row-path-guard-metadata '/^(thm ZatGuard$/,/^(/s/address n tag x y l f p McZero/address n tag x y f l p McZero/' ZatGuard
mutate row-path-guard-layout '/^(thm ZatGuard$/,/^(/s/safe start end old after before saved/safe start end after old before saved/' ZatGuard
mutate row-path-guard-result '/^(thm ZatGuard$/,/^(/s/RwBack (McRow U w) row same McSyntax syntax/RwBack (McRow S w) row same McSyntax syntax/' ZatGuard
mutate row-path-lambda-site '/^(thm ZatLambda$/,/^(/s/safe ty A j B l level data/safe ty B j B l level data/' ZatLambda
mutate row-path-lambda-level '/^(thm ZatLambda$/,/^(/s/safe ty A j B l level data/safe ty A j B l ty data/' ZatLambda
mutate row-path-lambda-domain '/^(thm ZatLambda$/,/^(/s/LzCode word idx addr len node x t a/LzCode word idx addr len node y t a/' ZatLambda
mutate row-path-lambda-body '/^(thm ZatLambda$/,/^(/s/LzCode word idx addr len node x t a/LzCode word idx addr len node x a t/' ZatLambda
mutate row-path-lambda-depth '/^(thm ZatLambda$/,/^(/s/domain kind fresh opened body close save P/body kind fresh opened domain close save P/' ZatLambda
mutate row-path-lambda-tag '/^(thm ZatLambda$/,/^(/s/returned (word Pk8) x u J q H c v product/returned (word Pk9) x u J q H c v product/' ZatLambda
mutate row-path-lambda-closed '/^(thm ZatLambda$/,/^(/s/returned (word Pk8) x u J q H c v product/returned (word Pk8) x t J q H c v product/' ZatLambda
mutate row-path-lambda-intermediate '/^(thm ZatLambda$/,/^(/s/returned (word Pk8) x u J q H c v product/returned (word Pk8) x u F q H c v product/' ZatLambda
mutate row-path-lambda-value '/^(thm ZatLambda$/,/^(/s/returned (word Pk8) x u J q H c v product/returned (word Pk8) x u J q H c w product/' ZatLambda
mutate row-path-permit-index '/^(thm ZatPermit$/,/^(/s/count natural law mux separate apart/count natural law mux apart separate/' ZatPermit
mutate row-path-permit-rooms '/^(thm ZatPermit$/,/^(/s/left (SzRoom raw key ZoFlag/right (SzRoom raw key ZoFlag/' ZatPermit
mutate row-path-permit-counter '/^(thm ZatPermit$/,/^(/s/quiet F ready fits/quiet G ready fits/' ZatPermit
mutate row-path-permit-hash '/^(thm ZatPermit$/,/^(/s/pick max limit alpha beta cutoff big bound back/pick max limit beta alpha cutoff big bound back/' ZatPermit
mutate row-path-permit-sizes '/^(thm ZatPermit$/,/^(/s/limit cutoff origin addr rows capacity slot bare/limit cutoff origin addr capacity rows slot bare/' ZatPermit
mutate row-path-permit-call '/^(thm ZatPermit$/,/^(/s/project i x y F j G m v call/project i y x F j G m v call/' ZatPermit
mutate row-path-permit-buckets '/^(thm ZatPermit$/,/^(/s/count empty zero blank counter observed/count zero empty blank counter observed/' ZatPermit
mutate row-path-permit-guard '/^(thm ZatPermit$/,/^(/s/stride frame closure tables observed back ZoEmpty/stride frame closure tables project back ZoEmpty/' ZatPermit
mutate row-path-lift-length '/^(thm ZatLift$/,/^(/s/ZuView live (addr Y) (len Y) X Y/ZuView live (addr Y) (len X) X Y/' ZatLift
mutate row-path-lift-witness '/^(thm ZatLift$/,/^(/s/paired F ready goal/paired H ready goal/' ZatLift
mutate row-path-lift-start '/^(thm ZatLift$/,/^(/s/pair (state G) (frame F G) valid before/pair (state G) (frame G F) valid before/' ZatLift
mutate row-path-lift-fields '/^(thm ZatLift$/,/^(/s/sim k x y F b H c w call/sim k y x F b H c w call/' ZatLift
mutate row-path-lift-budget '/^(thm ZatLift$/,/^(/s/resultRow k x y G b U c w made/resultRow k x y G c U b w made/' ZatLift
mutate row-path-lift-exit '/^(thm ZatLift$/,/^(/s/right (state U) (frame H U)/right (state U) (frame F U)/' ZatLift
mutate row-path-lift-transport '/^(thm ZatLift$/,/^(/s/local H U after/local F G before/' ZatLift
mutate row-path-lift-result '/^(thm ZatLift$/,/^(/s/McLive X w/McLive X x/' ZatLift
mutate row-path-raise-level '/^(thm ZatRaise$/,/^(/s/let next (word (BiS (idx x)))/let next (word (idx x))/' ZatRaise
mutate row-path-raise-return '/^(thm ZatRaise$/,/^(/s/returned tag next zero S mid H c v made/returned tag next zero S mid H c w made/' ZatRaise
mutate row-path-raise-entry '/^(thm ZatRaise$/,/^(/s/ready tag next zero S mid H c v made/ready tag next zero S mid E c v made/' ZatRaise
mutate row-path-raise-budget '/^(thm ZatRaise$/,/^(/s/nodes tag next zero S mid H c v made/nodes tag next zero S c H mid v made/' ZatRaise
mutate row-path-raise-trail '/^(thm ZatRaise$/,/^(/s/ZarPrep view lo S H/ZarPrep view lo H S/' ZatRaise
mutate row-path-raise-data '/^(thm ZatRaise$/,/^(/s/data H c v below made save/data H c v below save made/' ZatRaise
mutate row-path-raise-atoms '/^(thm ZatRaise$/,/^(/s/give g a b/give g b a/' ZatRaise
mutate type-path-fresh-limit '/^(thm ZasFresh$/,/^(/s/idx max pick slot B l nat fits/idx max pick slot Y l nat fits/' ZasFresh
mutate type-path-fresh-counter '/^(thm ZasFresh$/,/^(/s/origin B l Y l (Y slot)/origin B l Y l (B slot)/' ZasFresh
mutate type-path-fresh-preserve '/^(thm ZasFresh$/,/^(/s/quiet B ready fits/quiet Y reached fits/' ZasFresh
mutate type-path-fresh-update '/^(thm ZasFresh$/,/^(/s/step B Y base ready reached edit/step B Y base ready ready edit/' ZasFresh
mutate type-path-fresh-serial '/^(thm ZasFresh$/,/^(/s/nodes k (Y slot) x Y/nodes k (B slot) x Y/' ZasFresh
mutate type-path-fresh-budget '/^(thm ZasFresh$/,/^(/s/x Y l C m a made/x Y m C l a made/' ZasFresh
mutate type-path-fresh-history '/^(thm ZasFresh$/,/^(/s/ZarJoin view lo B Y C first/ZarJoin view lo B B C first/' ZasFresh
mutate type-path-fresh-entry '/^(thm ZasFresh$/,/^(/s/B C trail ready/B C trail reached/' ZasFresh
mutate type-path-fresh-exit '/^(thm ZasFresh$/,/^(/s/left (lo C) (ZaoQuiet/right (lo C) (ZaoQuiet/' ZasFresh
mutate type-path-fresh-column '/^(thm ZasFresh$/,/^(/s/ZarPrep view lo B C trail/ZarSilence view lo B C trail/' ZasFresh
mutate type-path-fresh-prefix '/^(thm ZasFresh$/,/^(/s/ZarPrep view lo B C trail/ZarPrep view lo B Y first/' ZasFresh
mutate type-path-lambda-domain '/^(thm ZasLambda$/,/^(/s/ty A j B l level x C m a read/ty A j B l level y C m a read/' ZasLambda
mutate type-path-lambda-budget '/^(thm ZasLambda$/,/^(/s/ty A j B l level x C m a read/ty A l B j level x C m a read/' ZasLambda
mutate type-path-lambda-counter '/^(thm ZasLambda$/,/^(/s/ty A j B l level x C m a read/ty A j B l level x B m a read/' ZasLambda
mutate type-path-lambda-fresh '/^(thm ZasLambda$/,/^(/s/read create kind data fresh/read create kind data opened/' ZasLambda
mutate type-path-lambda-site '/^(thm ZasLambda$/,/^(/s/kind data fresh)/kind domain fresh)/' ZasLambda
mutate type-path-lambda-mark '/^(thm ZasLambda$/,/^(/s/okA okF sx sz mx/okA okF sx sz mz/' ZasLambda
mutate type-path-lambda-body '/^(thm ZasLambda$/,/^(/s/domain kind fresh opened body close save P/domain kind fresh opened domain close save P/' ZasLambda
mutate type-path-lambda-save '/^(thm ZasLambda$/,/^(/s/mz data source result syntax/mz data result source syntax/' ZasLambda
mutate type-path-edit-target '/^(thm ZasEdit$/,/^(/s/McKeep S U prefix y/McKeep S U prefix x/' ZasEdit
mutate type-path-edit-field '/^(thm ZasEdit$/,/^(/s/McSetPointer S U McHeadAt/McSetPointer S U McTypeAt/' ZasEdit
mutate type-path-edit-tag '/^(thm ZasEdit$/,/^(/s/(put McW) prefix heads/(put McI) prefix heads/' ZasEdit
mutate type-path-edit-old '/^(thm ZasEdit$/,/^(/s/(prior x y) (valid x y)/(prior y x) (valid x y)/' ZasEdit
mutate type-path-edit-new '/^(thm ZasEdit$/,/^(/s/(prior x y) (valid x y)/(prior x y) (valid y x)/' ZasEdit
mutate type-path-blank-heap '/^(thm ZasBlank$/,/^(/s/ZasEdit S U McNone edit/ZasEdit U S McNone edit/' ZasBlank
mutate type-path-blank-source '/^(thm ZasBlank$/,/^(/s/dead (McLive S y)/dead (McLive S x)/' ZasBlank
mutate type-path-blank-state '/^(thm ZasBlank$/,/^(/s/dead (McLive S y)/dead (McLive U y)/' ZasBlank
mutate type-path-type-tag '/^(thm ZasType$/,/^(/s/ZasEdit S U (McOne McI t v)/ZasEdit S U (McOne McW t v)/' ZasType
mutate type-path-type-target '/^(thm ZasType$/,/^(/s/(McLive S b) False/(McLive S a) False/' ZasType
mutate type-path-type-field '/^(thm ZasType$/,/^(/s/McOne McI t v McW x y/McOne McI t v McI x y/' ZasType
mutate type-path-head-tag '/^(thm ZasHead$/,/^(/s/ZasEdit S U (McOne McW t v)/ZasEdit S U (McOne McI t v)/' ZasHead
mutate type-path-head-target '/^(thm ZasHead$/,/^(/s/(McLive S b)) value/(McLive S a)) value/' ZasHead
mutate type-path-head-state '/^(thm ZasHead$/,/^(/s/(McLive S b)) value/(McLive U b)) value/' ZasHead
mutate type-path-head-source '/^(thm ZasHead$/,/^(/s/McOne McW t v McW x y/McOne McW t v McW y x/' ZasHead
mutate type-path-boot-slot '/^(thm ZasBoot$/,/^(/s/view max slot L ptr origin zero/view max L slot ptr origin zero/' ZasBoot
mutate type-path-boot-target '/^(thm ZasBoot$/,/^(/s/boot x y hit/boot y x hit/' ZasBoot
mutate type-path-boot-live '/^(thm ZasBoot$/,/^(/s/McLive (view origin) y/McLive (view origin) x/' ZasBoot
mutate type-path-reach-origin '/^(thm ZasReach$/,/^(/s/actual origin L ptr H boot reached live/actual H L ptr origin boot reached live/' ZasReach
mutate type-path-reach-layout '/^(thm ZasReach$/,/^(/s/use bc bn B dc dn D setup/use bc bn D dc dn B setup/' ZasReach
mutate type-path-reach-memos '/^(thm ZasReach$/,/^(/s/len max pick write types/len max pick types write/' ZasReach
mutate type-path-reach-counter '/^(thm ZasReach$/,/^(/s/pick slot h b G c v live/pick slot h c G b v live/' ZasReach
mutate type-path-reach-allocation '/^(thm ZasReach$/,/^(/s/blank (word i) x y h b G c v call/blank (word i) y x h b G c v call/' ZasReach
mutate type-path-carry-prefix '/^(thm ZasCarry$/,/^(/s/ZakPrior X Y path/ZakPrior Y X path/' ZasCarry
mutate type-path-carry-column '/^(thm ZasCarry$/,/^(/s/McPointer McTypeAt Y x y/McPointer McHeadAt Y x y/' ZasCarry
mutate type-path-carry-live '/^(thm ZasCarry$/,/^(/s/McKeep X Y prefix t live/McKeep X Y prefix McZero live/' ZasCarry
mutate type-path-carry-key '/^(thm ZasCarry$/,/^(/s/McKeyKeep X Y prefix t live/McKeyKeep Y X prefix t live/' ZasCarry
mutate type-path-carry-syntax '/^(thm ZasCarry$/,/^(/s/RwBack (McRow Y t) (McRow X t)/RwBack (McRow X t) (McRow Y t)/' ZasCarry
mutate type-path-join-entry '/^(thm ZasJoin$/,/^(/s/let path (ZakPrep (view S) (view G))/let path (ZakPrep (view H) (view G))/' ZasJoin
mutate type-path-join-heap '/^(thm ZasJoin$/,/^(/s/ZakJoin (view S) (view H) (view G)/ZakJoin (view S) (view G) (view H)/' ZasJoin
mutate type-path-join-first '/^(thm ZasJoin$/,/^(/s/(view G) first (right live tail info)/(view G) first first/' ZasJoin
mutate type-path-join-live '/^(thm ZasJoin$/,/^(/s/left live tail info/right live tail info/' ZasJoin
mutate type-path-join-tail '/^(thm ZasJoin$/,/^(/s/right live tail info/left live tail info/' ZasJoin
mutate type-path-resume-child '/^(thm ZasResume$/,/^(/s/ZasJoin view lo S H L w prior child/ZasJoin view lo S H L v prior child/' ZasResume
mutate type-path-resume-prefix '/^(thm ZasResume$/,/^(/s/ZasJoin view lo S L G v path/ZasJoin view lo S H G v prior/' ZasResume
mutate type-path-resume-root '/^(thm ZasResume$/,/^(/s/ZasCarry view S L t path seen/ZasCarry view S L w path seen/' ZasResume
mutate type-path-resume-budget '/^(thm ZasResume$/,/^(/s/pick t L m G n w v write/pick t L n G m w v write/' ZasResume
mutate type-path-resume-result '/^(thm ZasResume$/,/^(/s/pick t L m G n w v write/pick t L m G n v w write/' ZasResume
mutate type-path-domain-input '/^(thm ZasDomain$/,/^(/s/read ty A j B l level kind data/read x A j B l level kind data/' ZasDomain
mutate type-path-domain-site '/^(thm ZasDomain$/,/^(/s/level kind data (ZakPrep/level kind kind (ZakPrep/' ZasDomain
mutate type-path-domain-local '/^(thm ZasDomain$/,/^(/s/create (word Pk3) x/create (word Pk1) x/' ZasDomain
mutate type-path-domain-budget '/^(thm ZasDomain$/,/^(/s/x B l C m a fresh safe/x B m C l a fresh safe/' ZasDomain
mutate type-path-domain-chain '/^(thm ZasDomain$/,/^(/s/ZakJoin (view A) (view B) (view C) first/ZakJoin (view A) (view C) (view B) first/' ZasDomain
mutate type-path-hit-pointer '/^(thm ZasHit$/,/^(/s/live t memo (slot/live memo t (slot/' ZasHit
mutate type-path-hit-source '/^(thm ZasHit$/,/^(/s/slot S t before seen/slot S memo before seen/' ZasHit
mutate type-path-hit-heap '/^(thm ZasHit$/,/^(/s/ZasDone view lo S H w/ZasDone view lo H H w/' ZasHit
mutate type-path-hit-handle '/^(thm ZasHit$/,/^(/s/let value (McLive A memo)/let value (McLive A t)/' ZasHit
mutate type-path-hit-column '/^(thm ZasHit$/,/^(/s/put McI x y/put McW x y/' ZasHit
mutate type-path-sort-handle '/^(thm ZasSort$/,/^(/s/(proven ty BiZ A j B l u call/(proven u BiZ A j B l ty call/' ZasSort
mutate type-path-sort-heaps '/^(thm ZasSort$/,/^(/s/(proven ty BiZ A j B l u call/(proven ty BiZ B j A l u call/' ZasSort
mutate type-path-sort-budgets '/^(thm ZasSort$/,/^(/s/(proven ty BiZ A j B l u call/(proven ty BiZ A l B j u call/' ZasSort
mutate type-path-sort-depth '/^(thm ZasSort$/,/^(/s/(BiSelf BiZ) start/(BiSelf (BiS BiZ)) start/' ZasSort
mutate type-path-sort-entry '/^(thm ZasSort$/,/^(/s/start seen (all u call)/seen start (all u call)/' ZasSort
mutate type-path-sort-mark '/^(thm ZasSort$/,/^(/s/(all u call) goal/call goal/' ZasSort
mutate type-path-sort-marked '/^(thm ZasSort$/,/^(/s/(left marked decode/(right marked decode/' ZasSort
mutate type-path-sort-read-heaps '/^(thm ZasSort$/,/^(/s/ty A j B l level run goal/ty B j A l level run goal/' ZasSort
mutate type-path-sort-read-level '/^(thm ZasSort$/,/^(/s/ty A j B l level run goal/ty A j B l ty run goal/' ZasSort
mutate type-path-sort-safe '/^(thm ZasSort$/,/^(/s/prep safe (right/prep start (right/' ZasSort
mutate type-path-sort-types '/^(thm ZasSort$/,/^(/s/(right (McLive (view B) u) prep rest)/(left (McLive (view B) u) prep rest)/' ZasSort
mutate type-path-editwrite-field '/^(thm ZasEditWrite$/,/^(/s/let i (FxFive (idx t)) (let ptr (addr H)/let i (FsSix (idx t)) (let ptr (addr H)/' ZasEditWrite
mutate type-path-editwrite-cell '/^(thm ZasEditWrite$/,/^(/s/CxPut pick H (ptr i) v/CxPut pick H (ptr i) t/' ZasEditWrite
mutate type-path-editwrite-value '/^(thm ZasEditWrite$/,/^(/s/HxPut inj sep pick ptr H size i v/HxPut inj sep pick ptr H size i t/' ZasEditWrite
mutate type-path-editwrite-live '/^(thm ZasEditWrite$/,/^(/s/ready live syntax value bound goal/ready live syntax live bound goal/' ZasEditWrite
mutate type-path-editwrite-old '/^(thm ZasEditWrite$/,/^(/s/(FbAt ptr H) (FbAt ptr E) S U t v/(FbAt ptr H) (FbAt ptr H) S U t v/' ZasEditWrite
mutate type-path-editwrite-flag '/^(thm ZasEditWrite$/,/^(/s/flag (raw U (idx t)) (raw U i)/flag (raw U (idx t)) (raw S i)/' ZasEditWrite
mutate type-path-bound-target '/^(thm ZasBound$/,/^(/s/write H t v ready seen value bound/write H v t ready seen value bound/' ZasBound
mutate type-path-bound-preserved '/^(thm ZasBound$/,/^(/s/McKeep S U prefix v value/McKeep S U prefix t value/' ZasBound
mutate type-path-bound-history '/^(thm ZasBound$/,/^(/s/step S U put base edit/step S S put base edit/' ZasBound
mutate type-path-bound-column '/^(thm ZasBound$/,/^(/s/let put (McOne McW t v)/let put (McOne McI t v)/' ZasBound
mutate type-path-bound-noninterference '/^(thm ZasBound$/,/^(/s/k (McWordEq z McZero) (McWordEq v v) False/k (McWordEq v v) (McWordEq z McZero) False/' ZasBound
mutate type-path-store-input '/^(thm ZasStore$/,/^(/s/max (idx t) v H b (CxExit G n w) call/max (idx t) t H b (CxExit G n w) call/' ZasStore
mutate type-path-store-budget '/^(thm ZasStore$/,/^(/s/H b (CxExit G n w) call/H n (CxExit G b w) call/' ZasStore
mutate type-path-store-key '/^(thm ZasStore$/,/^(/s/len pick t H b G n v w write/len pick w H b G n v w write/' ZasStore
mutate type-path-store-heap '/^(thm ZasStore$/,/^(/s/len pick t H b G n v w write/len pick t H b H n v w write/' ZasStore
mutate type-path-store-result '/^(thm ZasStore$/,/^(/s/v w write ready seen value/v v write ready seen value/' ZasStore
mutate synth-history-index-origin '/^(thm ZaqIndex$/,/^(/s/empty x y hit/empty y x hit/' ZaqIndex
mutate synth-history-index-clear '/^(thm ZaqIndex$/,/^(/s/clear x y entry/clear y x entry/' ZaqIndex
mutate synth-history-index-prior '/^(thm ZaqIndex$/,/^(/s/prev prev put stable before after edit/prev past put stable before after edit/' ZaqIndex
mutate synth-history-index-heaps '/^(thm ZaqIndex$/,/^(/s/stable start after prefix src dst/stable before after prefix src dst/' ZaqIndex
mutate synth-history-index-budget '/^(thm ZaqIndex$/,/^(/s/ZanAdd prev t d A a E b v/ZanAdd prev t d A b E a v/' ZaqIndex
mutate synth-history-index-trace '/^(thm ZaqIndex$/,/^(/s/nat call run (cache E next)/nat run call (cache E next)/' ZaqIndex
mutate synth-history-index-store '/^(thm ZaqIndex$/,/^(/s/prev next (McOne McW t v)/prev next (McOne McW v t)/' ZaqIndex
mutate synth-history-index-published '/^(thm ZaqIndex$/,/^(/s/tag McTag (saved next E)/tag McTag (saved prev E)/' ZaqIndex
mutate synth-history-local-gate '/^(thm ZaqLocal$/,/^(/s/(McWordEq k (word If12))/(McWordEq k (word Pk3))/' ZaqLocal
mutate synth-history-local-field '/^(thm ZaqLocal$/,/^(/s/max (idx root) y/max (idx root) x/' ZaqLocal
mutate synth-history-local-exit '/^(thm ZaqLocal$/,/^(/s/S mid (CxExit E r w) branch/S mid (CxExit S r w) branch/' ZaqLocal
mutate synth-history-local-history '/^(thm ZaqLocal$/,/^(/s/skip S E path/skip E S path/' ZaqLocal
mutate synth-history-local-budget '/^(thm ZaqLocal$/,/^(/s/stores root y S mid E r w/stores root y S r E mid w/' ZaqLocal
mutate synth-history-local-safe '/^(thm ZaqLocal$/,/^(/s/before after seen result save/after before seen result save/' ZaqLocal
mutate synth-history-local-source '/^(thm ZaqLocal$/,/^(/s/seen result save/result seen save/' ZaqLocal
mutate synth-history-parse-buckets '/^(thm ZaqParse$/,/^(/s/data D zero nat setup heads/data E zero nat setup heads/' ZaqParse
mutate synth-history-parse-links '/^(thm ZaqParse$/,/^(/s/RwInitialLinks m Rw7 A/RwInitialLinks m Rw5 A/' ZaqParse
mutate synth-history-parse-select '/^(thm ZaqParse$/,/^(/s/edges (table h bound)/edges (table n bound)/' ZaqParse
mutate synth-history-parse-append '/^(thm ZaqParse$/,/^(/s/McAllocate X Y v fresh/McAllocate X Y x fresh/' ZaqParse
mutate synth-history-parse-publish '/^(thm ZaqParse$/,/^(/s/ExPublish X Y L F h v G/ExPublish X Y L F h y G/' ZaqParse
mutate synth-history-parse-field '/^(thm ZaqParse$/,/^(/s/McSetPointer X Y McHeadAt/McSetPointer X Y McTypeAt/' ZaqParse
mutate synth-history-parse-saved '/^(thm ZaqParse$/,/^(/s/prefix heads t u memo/prefix types t u memo/' ZaqParse
mutate synth-history-parse-pointer '/^(thm ZaqParse$/,/^(/s/(read A t u) (old t u)/(read A t u) (old u t)/' ZaqParse
mutate synth-history-raise-level '/^(thm ZaqRaise$/,/^(/s/node root x S mid E r w branch/node root root S mid E r w branch/' ZaqRaise
mutate synth-history-raise-budget '/^(thm ZaqRaise$/,/^(/s/alloc H c v below/alloc H mid v below/' ZaqRaise
mutate synth-history-raise-history '/^(thm ZaqRaise$/,/^(/s/skip S H path/skip H S path/' ZaqRaise
mutate synth-history-raise-prefix '/^(thm ZaqRaise$/,/^(/s/ZakPrior T U prep/ZakPrior U T prep/' ZaqRaise
mutate synth-history-raise-source '/^(thm ZaqRaise$/,/^(/s/McKeyKeep T U prefix root live/McKeyKeep T U prefix v live/' ZaqRaise
mutate synth-history-raise-target '/^(thm ZaqRaise$/,/^(/s/stores root v H c E r w/stores root w H c E r w/' ZaqRaise
mutate synth-history-raise-syntax '/^(thm ZaqRaise$/,/^(/s/prior after src value save/prior after value src save/' ZaqRaise
mutate synth-history-raise-save '/^(thm ZaqRaise$/,/^(/s/skip H E here/skip H E path/' ZaqRaise
mutate synth-history-reads-call '/^(thm ZaqReads$/,/^(/s/tree head S active word idx addr len max levels/tree active S head word idx addr len max levels/' ZaqReads
mutate synth-history-reads-mark '/^(thm ZaqReads$/,/^(/s/tree S active word idx addr len max pick replace/tree S head word idx addr len max pick replace/' ZaqReads
mutate synth-history-reads-edit '/^(thm ZaqReads$/,/^(/s/view hs pick H t v/view hs pick H v t/' ZaqReads
mutate synth-history-reads-room '/^(thm ZaqReads$/,/^(/s/stride choice frame room/stride choice frame frame/' ZaqReads
mutate synth-history-reads-access '/^(thm ZaqReads$/,/^(/s/view hs stride frame/view hs stride room/' ZaqReads
mutate synth-history-reads-index '/^(thm ZaqReads$/,/^(/s/ZaqIndex view hs tree head/ZaqIndex view hs tree active/' ZaqReads
mutate synth-history-reads-empty '/^(thm ZaqReads$/,/^(/s/S stable empty/S stable (fn x MsWord y MsWord (empty y x))/' ZaqReads
mutate synth-history-sort-heap '/^(thm ZaqSort$/,/^(/s/word idx addr len max levels t A j B l level proven/word idx addr len max levels t B j A l level proven/' ZaqSort
mutate synth-history-sort-budget '/^(thm ZaqSort$/,/^(/s/A j B l level proven/A l B j level proven/' ZaqSort
mutate synth-history-sort-value '/^(thm ZaqSort$/,/^(/s/B l level proven path/B l t proven path/' ZaqSort
mutate synth-history-sort-mark '/^(thm ZaqSort$/,/^(/s/seen mark read run/seen read mark run/' ZaqSort
mutate synth-history-sort-path '/^(thm ZaqSort$/,/^(/s/proven path ready seen/proven ready path seen/' ZaqSort
mutate synth-history-sort-decode '/^(thm ZaqSort$/,/^(/s/let decode (ZanAtoms view tree word idx addr p atoms levels B)/let decode (ZanAtoms view tree word idx addr p atoms levels A)/' ZaqSort
mutate synth-history-sort-active '/^(thm ZaqSort$/,/^(/s/ZapSort inj sep keys D p atoms table view hs tree head origin active/ZapSort inj sep keys D p atoms table view hs tree head origin head/' ZaqSort
mutate synth-history-step-memo '/^(thm ZaqStep$/,/^(/s/memo McZero back (hist E)/root McZero back (hist E)/' ZaqStep
mutate synth-history-step-miss '/^(thm ZaqStep$/,/^(/s/nat absent run (hist E)/nat absent marked (hist E)/' ZaqStep
mutate synth-history-step-heap '/^(thm ZaqStep$/,/^(/s/mid start after seen marked run/mid after start seen marked run/' ZaqStep
mutate synth-history-step-fields '/^(thm ZaqStep$/,/^(/s/branch (arm root depth k x y/branch (arm root depth k y x/' ZaqStep
mutate synth-history-step-descent '/^(thm ZaqStep$/,/^(/s/arm root depth S budget E r w nat run/arm root (BiS depth) S budget E r w nat run/' ZaqStep
mutate synth-history-step-hit '/^(thm ZaqStep$/,/^(/s/nat present run (hist E)/nat present marked (hist E)/' ZaqStep
mutate synth-history-step-budget '/^(thm ZaqStep$/,/^(/s/dispatch S budget E r w/dispatch S r E r w/' ZaqStep
mutate synth-history-step-history '/^(thm ZaqStep$/,/^(/s/v MsWord (hist G)) path/v MsWord (hist S)) path/' ZaqStep
mutate synth-history-store-column '/^(thm ZaqStore$/,/^(/s/let i (FsSix (idx t))/let i (FxFive (idx t))/' ZaqStore
mutate synth-history-store-tag '/^(thm ZaqStore$/,/^(/s/let put (McOne McI t v)/let put (McOne McW t v)/' ZaqStore
mutate synth-history-store-address '/^(thm ZaqStore$/,/^(/s/CxPut pick H (addr H i) v/CxPut pick H (addr H j) v/' ZaqStore
mutate synth-history-store-safety '/^(thm ZaqStore$/,/^(/s/safe next ready/safe H before/' ZaqStore
mutate synth-history-store-result '/^(thm ZaqStore$/,/^(/s/writes H t v before/writes H v t before/' ZaqStore
mutate synth-history-store-bound '/^(thm ZaqStore$/,/^(/s/before source live room/before source live fits/' ZaqStore
mutate synth-history-store-head '/^(thm ZaqStore$/,/^(/s/(McWordEq b McZero) False/(McWordEq a McZero) False/' ZaqStore
mutate synth-history-quiet-entry '/^(thm ZaqQuiet$/,/^(/s/silent S E (path P/silent origin E (path P/' ZaqQuiet
mutate synth-history-quiet-exit '/^(thm ZaqQuiet$/,/^(/s/silent S E (path P/silent S S (path P/' ZaqQuiet
mutate synth-history-quiet-fold '/^(thm ZaqQuiet$/,/^(/s/path P base silent step/path P base step silent/' ZaqQuiet
mutate synth-history-quiet-prefix '/^(thm ZaqQuiet$/,/^(/s/silent S E (path P base silent step) quiet/silent S E base quiet/' ZaqQuiet
mutate synth-history-quiet-budget '/^(thm ZaqQuiet$/,/^(/s/(active t d H b G n v) (head t d H b G n v)/(active t d H b G n v) (head t d H n G b v)/' ZaqQuiet
mutate synth-history-promote-depth '/^(thm ZaqPromote$/,/^(/s/let next (BiS d)/let next d/' ZaqPromote
mutate synth-history-promote-natural '/^(thm ZaqPromote$/,/^(/s/(BiNext BiZ d nat)/nat/' ZaqPromote
mutate synth-history-promote-heap '/^(thm ZaqPromote$/,/^(/s/(hist S) marked path/(hist E) marked path/' ZaqPromote
mutate synth-history-promote-budget '/^(thm ZaqPromote$/,/^(/s/pair (mark t next S b E n w)/pair (mark t next S n E b w)/' ZaqPromote
mutate synth-history-promote-result '/^(thm ZaqPromote$/,/^(/s/pair (mark t next S b E n w)/pair (mark t next S b E n t)/' ZaqPromote
mutate synth-history-enter-budget '/^(thm ZaqEnter$/,/^(/s/ih x S mid A j ty/ih x S j A mid ty/' ZaqEnter
mutate synth-history-enter-mark '/^(thm ZaqEnter$/,/^(/s/okA sx mx domain path/okA sx domain mx path/' ZaqEnter
mutate synth-history-enter-prefix '/^(thm ZaqEnter$/,/^(/s/level reached data kind/level path data kind/' ZaqEnter
mutate synth-history-enter-sort '/^(thm ZaqEnter$/,/^(/s/use ty A j B l level/use x A j B l level/' ZaqEnter
mutate synth-history-enter-first '/^(thm ZaqEnter$/,/^(/s/skip B C after bc/skip B C reached bc/' ZaqEnter
mutate synth-history-enter-second '/^(thm ZaqEnter$/,/^(/s/skip C N (skip B C after bc) cn/skip B N after cn/' ZaqEnter
# Change definitions under fixed proofs and required conclusions.
mutate context-head-evidence-level-heap '/^(def ZamEvidence /,/^(/s/(McWordEq (XzFun idx addr H u) w)/(McWordEq (XzFun idx addr F u) w)/' '^ZamSort$'
mutate context-head-layer-hit-target '/^(def ZamLayer /,/^(/s/(BiSame (tree B v) (tree G v))/(BiSame (tree B v) (tree G t))/' '^ZamAdvance$'
mutate head-history-log-trace-heap '/^(def ZanLog /,/^(/s/(trace t d A a E b v)/(trace t d A a H b v)/' ZanHistory
mutate head-history-log-call-input '/^(def ZanLog /,/^(/s/(ZanAdd prev t d A a E b v)/(ZanAdd prev v d A a E b v)/' ZanHistory
# Keep every proof and claim fixed while changing the projected execution.
mutate head-model-leaf '/^(def ZaoBranch /,/^(/s/(len S) max (idx t) t/(len S) max (idx t) x/' ZaoRun
mutate head-model-quiet '/^(def ZaoQuiet /,/^(/s/(put McW x y)/(put McI x y)/' ZaoSilence
mutate head-model-result '/^(def ZaoTrace /,/^(/s/(tree G v)/(tree S v)/' ZaoWarm
mutate head-model-store '/^(def ZaoWrite /,/^(/s/(addr H i) v/(addr H i) t/' ZaoPublish
mutate head-model-let '/^(def ZaoBind /,/^(/s/(replace y x BiZ/(replace x y BiZ/' ZaoBinding
mutate head-model-beta '/^(def ZaoApply /,/^(/s/(ZaoQuiet view lo F H)/(ZaoQuiet view lo S H)/' ZaoApplication
mutate head-model-history '/^(def ZaoPost /,/^(/s/origin S past/origin G past/' ZaoResume
mutate head-model-budget '/^(def ZapPath /,/^(/s/(head t d H b G n v)/(head t d H n G b v)/' ZapHistory
mutate synth-model-hist '/^(def ZaqMark /,/^(/s/(hist S)/(hist E)/' ZaqPromote
mutate synth-model-skip '/^(def ZaqSkip /,/^(/s/(quiet S E)/(quiet E S)/' ZaqQuiet
mutate synth-model-domain '/^(def ZaqUse /,/^(/s/(tree A t)/(tree B t)/' ZaqEnter
mutate synth-model-miss '/^(def ZaqMiss /,/^(/s/(BiS depth)/depth/' ZaqStep
mutate synth-model-post '/^(def ZaqBoth /,/^(/s/(hist E)/(hist S)/' ZaqTravel
mutate synth-model-publish '/^(def ZaqSave /,/^(/s/pick t v H c E/pick v t H c E/' ZaqStore
mutate synth-model-alloc '/^(def ZaqAllocation /,/^(/s/(quiet S H)/(quiet H S)/' ZaqRaise
mutate synth-model-pi '/^(def ZaqLinks /,/^(/s/(site t F b G q level2)/(site t F q G b level2)/' ZaqBinder
mutate synth-model-close '/^(def ZaqLamLinks /,/^(/s/(quiet F H)/(quiet H F)/' ZaqLambda
mutate synth-model-seen '/^(def ZaqSite /,/^(/s/(KzSeen view A t)/(KzSeen view B t)/' ZaqSort
mutate physical-model-hit '/^(def ZarBlank /,/^(/s/(McEdit (view F) (view H) McNone)/(McEdit (view H) (view F) McNone)/' ZarGuard
mutate physical-model-step '/^(def ZarTrail /,/^(/s/(P F) (lo F) (lo H)/(P F) (lo H) (lo F)/' ZarStart
mutate physical-model-hold '/^(def ZarHold /,/^(/s/(ZaoQuiet view lo A B)/(ZaoQuiet view lo B A)/' ZarMove
mutate physical-model-node '/^(def ZarNodes /,/^(/s/(node k x y F b H c w)/(node k y x F b H c w)/' ZarStep
mutate physical-model-let '/^(def ZarBind /,/^(/s/(replace y x BiZ/(replace x y BiZ/' ZarHead
mutate physical-model-beta '/^(def ZarApply /,/^(/s/(XzArg idx addr F f) y BiZ/(XzArg idx addr S f) y BiZ/' ZarHead
mutate physical-model-cache '/^(def ZarData /,/^(/s/FxFive (idx t)/FsSix (idx t)/' ZarHead
mutate physical-model-path '/^(def ZarPath /,/^(/s/(lo H)/(lo S)/' ZarReads
mutate physical-model-output '/^(def ZarReady /,/^(/s/(lo H)/(lo F)/' ZarAfter
mutate physical-model-fresh '/^(def ZarNew /,/^(/s/k x B l C m a/k x B m C l a/' ZarBinder
mutate physical-model-pi '/^(def ZarLinks /,/^(/s/y a C m N n z/y a C n N m z/' ZarBinder
mutate physical-model-lambda '/^(def ZarLamLinks /,/^(/s/node x t a F b/node t x a F b/' ZarLambda
mutate physical-model-site '/^(def ZarFields /,/^(/s/(ZafMemo idx addr S root)/(ZafMemo idx addr E root)/' ZarDispatch
mutate type-model-live '/^(def ZasLive /,/^(/s/McPointer McHeadAt S x y/McPointer McTypeAt S x y/' ZasEdit
mutate type-model-write '/^(def ZasWrite /,/^(/s/FxFive (idx t)/FsSix (idx t)/' ZasBound
mutate type-model-post '/^(def ZasPost /,/^(/s/(mark t d S b G n v)/(mark t d S n G b v)/' ZasSort
mutate type-model-returned '/^(def ZasDone /,/^(/s/McLive (view G) v/McLive (view S) v/' ZasJoin
mutate type-model-opened '/^(def ZasOpen /,/^(/s/(replace t a i mode fuel F b H c v)/(replace a t i mode fuel F b H c v)/' ZasBinding
mutate type-model-read '/^(def ZasRead /,/^(/s/(site t A j B l level)/(site t B j A l level)/' ZasDomain
mutate type-model-create '/^(def ZasNew /,/^(/s/(ZakPrep (view B) (view C))/(ZakPrep (view C) (view B))/' ZasDomain
mutate type-model-links '/^(def ZasLinks /,/^(/s/site t F b G q level2/site ty F b G q level2/' ZasBinder
mutate type-model-lambda '/^(def ZasLamLinks /,/^(/s/site ty A j B l level/site ty B j A l level/' ZasLambda
mutate type-model-fields '/^(def ZasFields /,/^(/s/ZafMemo idx addr S root/ZafMemo idx addr E root/' ZasDispatch
mutate row-model-row '/^(def ZatRow /,/^(/s/KzSeen view H w/KzSeen view F w/' ZatGuard
mutate row-model-site '/^(def ZatSite /,/^(/s/(lo A)/(lo B)/' ZatStart
mutate row-model-read '/^(def ZatRead /,/^(/s/KSort (UvSucc i)/KSort i/' ZatRaise
mutate row-model-product '/^(def ZatLinks /,/^(/s/site t F b G q level2/site ty F b G q level2/' ZatBinder
mutate row-model-lambda '/^(def ZatLamLinks /,/^(/s/site ty A j B l level/site ty B j A l level/' ZatLambda
mutate row-model-fields '/^(def ZatFields /,/^(/s/ZafMemo idx addr S root/ZafMemo idx addr E root/' ZatDispatch
mutate growth-model-depth '/^(def ZauMark /,/^(/s/(BiNat d)/(BiNat b)/' ZauBinder
mutate growth-model-target '/^(def ZauAt /,/^(/s/(KzSeen view S t)/(KzSeen view E t)/' ZauBody
mutate growth-model-lambda '/^(def ZauLamLinks /,/^(/s/site ty A j B l level/site ty B j A l level/' ZauLambda
mutate growth-model-product '/^(def ZauLinks /,/^(/s/site t F b G q level2/site ty F b G q level2/' ZauBinder
mutate growth-model-fields '/^(def ZauFields /,/^(/s/ZafMemo idx addr S root/ZafMemo idx addr E root/' ZauStep
mutate growth-model-arms '/^(def ZauArms /,/^(/s/root x S mid E r w))/root x S r E mid w))/' ZauStep
mutate growth-model-descent '/^(def ZauLayer /,/^(/s/infer (BiS depth)/infer depth/' ZauStep
mutate operand-model-reads-left '/^(def ZavReads /,/^(/s/XzFun idx addr S t/XzTag idx addr S t/' ZavFetch
mutate operand-model-reads-right '/^(def ZavReads /,/^(/s/XzArg idx addr S t/XzFun idx addr S t/' ZavFetch
mutate operand-model-reads-tag '/^(def ZavReads /,/^(/s/KzBinary word (XzTag/KzBinary word (XzArg/' ZavFetch
mutate operand-model-reads-bound '/^(def ZavReads /,/^(/s/(BiLt (BiS (BiS i))/(BiLt (BiS i)/' ZavFetch
mutate operand-model-open-input '/^(def ZavOpenSpec /,/^(/s/(KzSeen view F a)/(KzSeen view F t)/' ZavOpenStep
mutate operand-model-open-output '/^(def ZavOpenSpec /,/^(/s/(KzSeen view H w)/(KzSeen view F w)/' ZavOpenStep
mutate operand-model-product-mark '/^(def ZavLinks /,/^(/s/(mark z (BiS depth) N n F b t)/(mark y (BiS depth) N n F b t)/' ZavBinder
mutate operand-model-product-syntax '/^(def ZavLinks /,/^(/s/(tree C a) (tree N z)/(tree N a) (tree C z)/' ZavBinder
mutate operand-model-lambda-mark '/^(def ZavLamLinks /,/^(/s/(mark z (BiS depth) N n F b t)/(mark y (BiS depth) N n F b t)/' ZavLambda
mutate operand-model-lambda-syntax '/^(def ZavLamLinks /,/^(/s/(tree C a) (tree N z)/(tree N a) (tree C z)/' ZavLambda
mutate operand-model-local-operand '/^(def ZavLocalRows /,/^(/s/(KzSeen view S y)/(KzSeen view S x)/' ZavStep
mutate operand-model-fields-memo '/^(def ZavFields /,/^(/s/ZafMemo idx addr S root/ZafMemo idx addr E root/' ZavStep
mutate operand-model-fields-heap '/^(def ZavFields /,/^(/s/(lo S) (lo E)/(lo E) (lo S)/' ZavStep
mutate operand-model-fields-charge '/^(def ZavFields /,/^(/s/FgLimit depth budget mid/FgLimit depth mid budget/' ZavStep
mutate sort-model-index-column '/^(def ZawLive /,/^(/s/McPointer McTypeAt S x y/McPointer McHeadAt S x y/' ZawEdit
mutate sort-model-index-target '/^(def ZawLive /,/^(/s/(McLive S y)/(McLive S x)/' ZawEdit
mutate sort-model-kids-tag '/^(def ZawKids /,/^(/s/KzBinary word (XzTag/KzBinary word (XzFun/' ZawOperands
mutate sort-model-kids-first '/^(def ZawKids /,/^(/s/(XzFun idx addr S t)/(XzArg idx addr S t)/' ZawOperands
mutate sort-model-kids-second '/^(def ZawKids /,/^(/s/(XzArg idx addr S t)/(XzFun idx addr S t)/' ZawOperands
mutate sort-model-head-result-heap '/^(def ZawHeadResult /,/^(/s/(KzSeen view G v)/(KzSeen view S v)/' ZawHeadHit
mutate sort-model-head-result-path '/^(def ZawHeadResult /,/^(/s/ZasDone view lo S G v/ZasDone view lo G S v/' ZawHeadHit
mutate sort-model-head-strong-depth '/^(def ZawHeadStrong /,/^(/s/(BiNat d)/(BiNat b)/' ZawHeadResume
mutate sort-model-head-strong-term '/^(def ZawHeadStrong /,/^(/s/KzSeen view S t/KzSeen view S v/' ZawHeadResume
mutate sort-model-head-strong-result '/^(def ZawHeadStrong /,/^(/s/ZawHeadResult view lo S G v/ZawHeadResult view lo S G t/' ZawHeadResume
mutate sort-model-head-post-guard '/^(def ZawHeadPost /,/^(/s/(lo S)/(lo G)/' ZawHeadRun
mutate sort-model-head-post-handle '/^(def ZawHeadPost /,/^(/s/KzSeen view S t/KzSeen view G t/' ZawHeadRun
mutate sort-model-head-post-result '/^(def ZawHeadPost /,/^(/s/ZasDone view lo S G v/ZasDone view lo S G t/' ZawHeadRun
mutate sort-model-done-exit '/^(def ZawDone /,/^(/s/(lo E)/(lo S)/' ZawSave
mutate sort-model-done-handle '/^(def ZawDone /,/^(/s/KzSeen view E w/KzSeen view S w/' ZawSave
mutate sort-model-done-order '/^(def ZawDone /,/^(/s/(view S) (view E)/(view E) (view S)/' ZawSave
mutate sort-model-index-tag '/^(def ZawIndex /,/^(/s/ZafMemo idx addr S t/XzTag idx addr S t/' ZawObserve
mutate sort-model-index-visible '/^(def ZawIndex /,/^(/s/KzSeen view S m/KzSeen view S t/' ZawObserve
mutate sort-model-full-visible '/^(def ZawFull /,/^(/s/KzSeen view A t/KzSeen view B t/' ZawFill
mutate sort-model-full-guard '/^(def ZawFull /,/^(/s/(lo A)/(lo B)/' ZawFill
mutate sort-model-at-result '/^(def ZawAt /,/^(/s/ZawDone view lo S E w/ZawDone view lo S E t/' ZawAlong
mutate sort-model-at-depth '/^(def ZawAt /,/^(/s/infer t d S b/infer t b S d/' ZawAlong
mutate sort-model-track-body '/^(def ZawTrack /,/^(/s/infer z (BiS depth) N/infer y (BiS depth) N/' ZawBinder
mutate sort-model-track-entry '/^(def ZawTrack /,/^(/s/(lo S)/(lo N)/' ZawBinder
mutate sort-model-read-call '/^(def ZawRead /,/^(/s/max head t A j/max head level A j/' ZawReadSort
mutate sort-model-read-result '/^(def ZawRead /,/^(/s/(lo B)/(lo A)/' ZawReadSort
mutate sort-model-pair-kind '/^(def ZawPair /,/^(/s/head ty A j B/head t A j B/' ZawAlong
mutate sort-model-pair-return '/^(def ZawPair /,/^(/s/view lo S F t/view lo N F t/' ZawAlong
mutate sort-model-site-head-depth '/^(def ZawSite /,/^(/s/head t BiZ A j/head t j A j/' ZawRecursive
mutate sort-model-site-marked-depth '/^(def ZawSite /,/^(/s/hot t BiZ A j/hot t j A j/' ZawRecursive
mutate sort-model-site-operand '/^(def ZawSite /,/^(/s/hot t BiZ A j/hot level BiZ A j/' ZawRecursive
mutate sort-model-site-returned '/^(def ZawSite /,/^(/s/hot t BiZ A j B l u/hot t BiZ A j B l t/' ZawRecursive
mutate sort-model-site-budget '/^(def ZawSite /,/^(/s/head t BiZ A j B l u/head t BiZ A l B j u/' ZawRecursive
mutate reduction-model-let-depth '/^(def ZaxBind /,/^(/s/mark z (BiS d) H/mark z d H/' ZaxHead
mutate reduction-model-let-exit '/^(def ZaxBind /,/^(/s/tree H z/tree S z/' ZaxHead
mutate reduction-model-app-tag '/^(def ZaxApply /,/^(/s/XzTag idx addr F f/XzTag idx addr S f/' ZaxHead
mutate reduction-model-app-budget '/^(def ZaxApply /,/^(/s/mark x (BiS d) S mid F k f/mark x (BiS d) S k F mid f/' ZaxHead
mutate reduction-model-data-cost '/^(def ZaxData /,/^(/s/HmHeadLimit d b mid/HmHeadLimit d mid b/' ZaxHead
mutate reduction-model-data-slot '/^(def ZaxData /,/^(/s/FxFive (idx t)/BiS (FxFive (idx t))/' ZaxHead
mutate history-model-tags-sort '/^(def ZayTags /,/^(/s/(word HxSort)/(word Pk2)/' ZayDecode
mutate history-model-tags-bound '/^(def ZayTags /,/^(/s/(word Pk2)/(word Pk3)/' ZayDecode
mutate history-model-tags-leaf '/^(def ZayTags /,/^(/s/KzLeaf word (word Pk3)/KzLeaf word (word Pk8)/' ZayDecode
mutate history-model-at-source '/^(def ZayAt /,/^(/s/(P S) (P E)/(P E) (P E)/' ZayAlong
mutate history-model-at-budget '/^(def ZayAt /,/^(/s/infer t d S b E r w/infer t d S r E b w/' ZayAlong
mutate history-model-read-target '/^(def ZayRead /,/^(/s/And (P B)/And (P A)/' ZayReadSort
mutate history-model-read-prefix '/^(def ZayRead /,/^(/s/McPrefix (view S) (view B)/McPrefix (view A) (view B)/' ZayReadSort
mutate history-model-pair-target '/^(def ZayPair /,/^(/s/And (P F)/And (P N)/' ZayAlong
mutate history-model-pair-depth '/^(def ZayPair /,/^(/s/infer z (BiS depth)/infer z depth/' ZayAlong
mutate parse-model-guard-syntax '/^(def ZazKeys /,/^(/s/(McSyntax row)/(Not (McSyntax row))/' ZazAtomic
mutate parse-model-guard-left '/^(def ZazKeys /,/^(/s/(McL row) a/(McR row) a/' ZazAtomic
mutate parse-model-guard-right '/^(def ZazKeys /,/^(/s/(McR row) b/(McR row) a/' ZazAtomic
mutate parse-model-guard-base '/^(def ZazKeys /,/^(/s/(McB row) McZero/(McB row) b/' ZazAtomic
mutate parse-model-guard-atom-pointer '/^(def ZazKeys /,/^(/s/x McZero McZero) McZero McZero/x McZero McZero) x McZero/' ZazAtomic
mutate parse-model-guard-branch-tag '/^(def ZazKeys /,/^(/s/(ZazBranch j)/(ZazAtom j)/' ZazAtomic
mutate parse-model-guard-branch-swap '/^(def ZazKeys /,/^(/s/x y McZero) x y/x y McZero) y x/' ZazAtomic
mutate parse-model-log-full-array '/^(def ZazFull /,/^(/s/log S T/log S B/' ZazTransfer
mutate parse-model-log-full-direction '/^(def ZazFull /,/^(/s/EzCopy B L T/EzCopy T L B/' ZazTransfer
mutate parse-model-log-ready-initial '/^(def ZazReady /,/^(/s/log S D/log S B/' ZazMove
mutate parse-model-log-ready-copy '/^(def ZazReady /,/^(/s/EzCopy D L B/EzCopy B L D/' ZazMove
mutate parse-model-log-ready-later '/^(def ZazReady /,/^(/s/ZazFull L log S B/ZazFull L log S D/' ZazMove
mutate parse-model-state-counter '/^(def ZazState /,/^(/s/McWordEq (F slot) McZero/McWordEq (F L) McZero/' ZazInitial
mutate parse-model-state-sentinel '/^(def ZazState /,/^(/s/McLive (view F) McZero/McLive (view F) (F slot)/' ZazInitial
mutate parse-model-state-ready '/^(def ZazState /,/^(/s/ZazReady L D log/ZazReady slot D log/' ZazInitial
mutate parse-model-state-output '/^(def ZazResult /,/^(/s/(I H)/(I F)/' ZazIssue
mutate parse-model-state-prefix '/^(def ZazResult /,/^(/s/McPrefix (view F) (view H)/McPrefix (view H) (view F)/' ZazIssue
mutate parse-model-state-visible '/^(def ZazResult /,/^(/s/KzSeen view H w/KzSeen view F w/' ZazIssue
mutate parse-model-state-array '/^(def ZazResult /,/^(/s/log (view H) (FbAt ptr H)/log (view H) (FbAt ptr F)/' ZazIssue
mutate parse-model-tags-sort '/^(def ZazAtom /,/^(/s/(P HxSort)/(P Pk3)/' ZazLeaf
mutate parse-model-tags-bound '/^(def ZazAtom /,/^(/s/(P Pk2)/(P Pk3)/' ZazLeaf
mutate parse-model-tags-nat '/^(def ZazAtom /,/^(/s/(P Pk4)/(P Pk3)/' ZazLeaf
mutate parse-model-tags-lit '/^(def ZazAtom /,/^(/s/(P Pk5)/(P Pk3)/' ZazLeaf
mutate parse-model-tags-succ '/^(def ZazAtom /,/^(/s/(P Pk6)/(P Pk3)/' ZazLeaf
mutate parse-model-tags-rec '/^(def ZazAtom /,/^(/s/(P Pk7)/(P Pk3)/' ZazLeaf
mutate parse-model-tags-prim '/^(def ZazAtom /,/^(/s/(P (BiS (BiS Pk11)))/(P (BiS Pk11))/' ZazLeaf
mutate parse-model-tags-pi '/^(def ZazBranch /,/^(/s/(P Pk8)/(P Pk3)/' ZazFork
mutate parse-model-tags-lam '/^(def ZazBranch /,/^(/s/(P Pk9)/(P Pk3)/' ZazFork
mutate parse-model-tags-app '/^(def ZazBranch /,/^(/s/(P Pk10)/(P Pk3)/' ZazFork
mutate parse-model-tags-let '/^(def ZazBranch /,/^(/s/(P Pk11)/(P Pk3)/' ZazFork
mutate parse-model-tree-atom '/^(def ZazParse /,/^(/s/(actual (word j) x McZero/(actual (word j) x x/' ZazRun
mutate parse-model-tree-tag '/^(def ZazParse /,/^(/s/(ZazBranch j)/(ZazAtom j)/' ZazRun
mutate parse-model-tree-order '/^(def ZazParse /,/^(/s/(R A m B n y)/(R F m B n y)/' ZazRun
mutate parse-model-tree-budget '/^(def ZazParse /,/^(/s/x y B n H c w/x y B m H c w/' ZazRun
mutate parse-model-tree-result '/^(def ZazParse /,/^(/s/x y B n H c w/x y B n H c y/' ZazRun
mutate telescope-model-sequence-base '/^(def ZbaSequence /,/^(/s/R origin before BiZ/R origin before (BiS BiZ)/' ZbaSequenceNil
mutate telescope-model-sequence-prior '/^(def ZbaSequence /,/^(/s/(R F b j)/(R origin b j)/' ZbaSequenceNil
mutate telescope-model-sequence-record '/^(def ZbaSequence /,/^(/s/(rules j)/(rules (BiS j))/' ZbaSequenceNil
mutate telescope-model-sequence-budget '/^(def ZbaSequence /,/^(/s/step F b G m/step F m G b/' ZbaSequenceNil
mutate telescope-model-sequence-count '/^(def ZbaSequence /,/^(/s/R G m (BiS j)/R G m j/' ZbaSequenceNil
mutate telescope-model-sequence-exit '/^(def ZbaSequence /,/^(/s/(R H c n)/(R origin c n)/' ZbaSequenceExtend
mutate telescope-model-telescope-root '/^(def ZbaTelescope /,/^(/s/actual F b S m t/actual F b S m w/' ZbaTelescopeStep
mutate telescope-model-telescope-depth '/^(def ZbaTelescope /,/^(/s/infer t BiZ S m/infer t (BiS BiZ) S m/' ZbaTelescopeStep
mutate telescope-model-telescope-synth-state '/^(def ZbaTelescope /,/^(/s/infer t BiZ S m/infer t BiZ F m/' ZbaTelescopeStep
mutate telescope-model-telescope-synth-budget '/^(def ZbaTelescope /,/^(/s/infer t BiZ S m/infer t BiZ S b/' ZbaTelescopeStep
mutate telescope-model-telescope-sort-input '/^(def ZbaTelescope /,/^(/s/head w E r H c/head t E r H c/' ZbaTelescopeStep
mutate telescope-model-telescope-sort-budget '/^(def ZbaTelescope /,/^(/s/head w E r H c/head w E m H c/' ZbaTelescopeStep
mutate telescope-model-telescope-sort-exit '/^(def ZbaTelescope /,/^(/s/head w E r H c/head w E r E c/' ZbaTelescopeStep
mutate sort-model-site-exit '/^(def ZawSite /,/^(/s/ZanAtoms view tree word idx addr p atoms levels B/ZanAtoms view tree word idx addr p atoms levels A/' ZawRecursive
mutate append-false-check '/^(thm JaDeclStep$/,/^(thm JaAskStep$/s/(MjCount count False)/(MjCount count MdTrue)/' JaDeclStep
# Re-translate changed source. Skip the review copy comparison here so
# the HOL proof itself must reject these well-formed translated programs.
replace_fragment() {
    if cmp -s changed "$1.def"; then echo "Ineffective edit $2" >&2; exit 1; fi
    sed -n "1,/^; begin $1\$/p" derivations > altered
    cat changed >> altered
    sed -n "/^; end $1\$/,\$p" derivations >> altered
    frame altered claims > invalid
    refuse "$2"
    grep -Eq "$3" log || { cat log >&2; echo "Unexpected refusal for $2" >&2; exit 1; }
}
# Replay projections from the exact C translation unit used to build
# dependent. A changed but recognized body must fail at its own proof.
change_runtime() {
    case "$1" in
        hostread) part=host-vector ;;
        mainread) part=host-input ;;
        runread) part=driver-scan ;;
        skipread) part=driver-skip ;;
        initread) part=driver-fill ;;
        storeinit) part=invert-zn-code ;;
        telread) part=loader-read ;;
        primread) part=loader-lookup ;;
        nodestore) part=invert-e-code ;;
        bucketread) part=invert-zc-code ;;
        walkread) part=invert-zg-code ;;
        headread) part=invert-h-code ;;
        letread) part=invert-j-code ;;
        replread) part=invert-k-code ;;
        closeread) part=invert-l-code ;;
        betaread) part=invert-n-code ;;
        appread) part=invert-s-code ;;
        eqread) part=invert-t-code ;;
        structread) part=invert-u-code ;;
        neutralread) part=invert-v-code ;;
        specread) part=invert-x-code ;;
        freshread) part=invert-z-code ;;
        *) exit 2 ;;
    esac
    sed "$2" dependent.c > altered.c
    if [ "$1" = letread ]; then
        ./headread let < altered.c > changed
    elif [ "$1" = storeinit ]; then
        ./initread stores < altered.c > changed
    elif [ "$1" = bucketread ]; then
        ./nodestore bucket < altered.c > changed
    elif [ "$1" = walkread ]; then
        ./nodestore walk < altered.c > changed
    elif [ "$1" = replread ]; then
        ./headread replace < altered.c > changed
    elif [ "$1" = closeread ]; then
        ./headread close < altered.c > changed
    elif [ "$1" = betaread ]; then
        ./headread beta < altered.c > changed
    elif [ "$1" = appread ]; then
        ./headread app < altered.c > changed
    elif [ "$1" = eqread ]; then
        ./headread equal < altered.c > changed
    elif [ "$1" = structread ]; then
        ./headread structural < altered.c > changed
    elif [ "$1" = neutralread ]; then
        ./headread neutral < altered.c > changed
    elif [ "$1" = specread ]; then
        ./headread speculate < altered.c > changed
    elif [ "$1" = freshread ]; then
        ./headread fresh < altered.c > changed
    else
        "./$1" < altered.c > changed
    fi
    replace_fragment "$part" "$2" "$3"
}
bad_runtime() {
    sed "$2" dependent.c > altered.c
    if cmp -s dependent.c altered.c; then echo "No change for $2" >&2; exit 1; fi
    rc=0
    if [ "$1" = appdispatch ]; then
        ./primread app < altered.c > changed || rc=$?
    elif [ "$1" = storeinit ]; then
        ./initread stores < altered.c > changed || rc=$?
    elif [ "$1" = bucketread ]; then
        ./nodestore bucket < altered.c > changed || rc=$?
    elif [ "$1" = walkread ]; then
        ./nodestore walk < altered.c > changed || rc=$?
    elif [ "$1" = reserveread ]; then
        ./nodestore reserve < altered.c > changed || rc=$?
    elif [ "$1" = eqread ]; then
        ./headread equal < altered.c > changed || rc=$?
    elif [ "$1" = structread ]; then
        ./headread structural < altered.c > changed || rc=$?
    elif [ "$1" = neutralread ]; then
        ./headread neutral < altered.c > changed || rc=$?
    elif [ "$1" = specread ]; then
        ./headread speculate < altered.c > changed || rc=$?
    elif [ "$1" = freshread ]; then
        ./headread fresh < altered.c > changed || rc=$?
    else
        "./$1" < altered.c > changed || rc=$?
    fi
    test "$rc" = 1 && test ! -s changed || { echo "Expected reader refusal for $2" >&2; exit 1; }
    count=$((count+1))
}
change_runtime eqread '/^m_opt_bool f_[0-9]*_equal(.*) {$/,/^}$/s/ = 3ULL;/ = 2ULL;/' TzCode
change_runtime eqread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/ = v_tries;$/s/ = 2048ULL;/ = 4096ULL;/' TzCode
change_runtime eqread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/ = v_tries;$/s/ = 0ULL;/ = 1ULL;/' TzCode
change_runtime eqread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/ = v_tries;$/s/ = 1ULL;/ = 2ULL;/' TzCode
change_runtime eqread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_k = / { / = v_tries;$/,/^m_usize v_s = /s/ = 0ULL;/ = 1ULL;/; }' TzCode
change_runtime eqread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_k = / { / = v_tries;$/,/^m_usize v_s = / { / = v_l;$/ { n;n;s/ = 10ULL;/ = 9ULL;/; }; }; }' TzCode
change_runtime eqread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_k = / { / = v_tries;$/,/^m_usize v_s = / { / = v_r;$/ { n;n;s/ = 10ULL;/ = 9ULL;/; }; }; }' TzCode
change_runtime eqread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_k = / { / = v_l;$/ { n;s/ = 0ULL;/ = 1ULL;/; }; }' TzCode
change_runtime eqread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_k = / { / = v_r;$/ { n;s/ = 0ULL;/ = 1ULL;/; }; }' TzCode
bad_runtime eqread '/^m_opt_bool f_[0-9]*_equal(.*) {$/,/^}$/s/ = v_l;/ = v_r;/'
bad_runtime eqread '/^m_opt_bool f_[0-9]*_equal(.*) {$/,/^}$/s/ = v_r;/ = v_l;/'
bad_runtime eqread '/^m_opt_bool f_[0-9]*_equal(.*) {$/,/^}$/s/ = v_depth;/ = v_l;/'
bad_runtime eqread '/^m_opt_bool f_[0-9]*_equal(.*) {$/,/^}$/s/ = f_[0-9]*_compare(/ = f_0_compare(/'
bad_runtime eqread '/^m_opt_bool f_[0-9]*_equal(.*) {$/,/^}$/s/_compare(\(t[0-9_]*\),\(t[0-9_]*\),\(t[0-9_]*\),/_compare(\1,\3,\2,/'
bad_runtime eqread '/^m_opt_bool f_[0-9]*_equal(.*) {$/,/^}$/s/return t[0-9_]*;/return (m_opt_bool){0};/'
bad_runtime eqread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/ = v_tries;$/s/>(m_int)/>=(m_int)/'
bad_runtime eqread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/ = v_tries;$/s/if (!/if (/'
bad_runtime eqread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/ = v_tries;$/s/==(m_int)/!=(m_int)/'
bad_runtime eqread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/ = v_tries;$/s/ = sub(/ = add(/'
bad_runtime eqread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/ = v_tries;$/s/ = v_l;/ = v_r;/'
bad_runtime eqread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/ = v_tries;$/s/ = 1;$/ = 0;/'
bad_runtime eqread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/ = v_tries;$/s/){1,t/){0,t/'
bad_runtime eqread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_k = / { / = v_tries;$/,/^m_usize v_s = /s/ = v_tries;/ = v_depth;/; }'
bad_runtime eqread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_k = / { / = v_tries;$/,/^m_usize v_s = /s/ = f_[0-9]*_tag(/ = f_0_tag(/; }'
bad_runtime eqread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_k = / { / = v_tries;$/,/^m_usize v_s = /s/>(m_int)/<(m_int)/; }'
bad_runtime eqread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_k = / { / = v_tries;$/,/^m_usize v_s = /s/ = v_l;/ = v_r;/; }'
bad_runtime eqread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_k = / { / = v_tries;$/,/^m_usize v_s = /s/ = v_r;/ = v_l;/; }'
bad_runtime eqread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_k = / { / = v_tries;$/,/^m_usize v_s = /s/==(m_int)/!=(m_int)/; }'
bad_runtime eqread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_k = /s/ = f_[0-9]*_head(/ = f_0_head(/'
bad_runtime eqread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_k = /s/^if(!/if(/'
bad_runtime eqread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_k = /s/ = v_l;/ = v_r;/'
bad_runtime eqread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_k = /s/ = v_r;/ = v_l;/'
bad_runtime eqread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_k = / { /^m_usize v_v = /,/^m_usize v_k = /s/ = v_u;/ = v_v;/; }'
bad_runtime eqread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_k = / { /^m_usize v_v = /,/^m_usize v_k = /s/ = v_v;/ = v_u;/; }'
bad_runtime eqread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_k = / { /^m_usize v_v = /,/^m_usize v_k = /s/==(m_int)/!=(m_int)/; }'
bad_runtime eqread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_k = / { /^m_usize v_v = /,/^m_usize v_k = /s/ = 1;$/ = 0;/; }'
bad_runtime eqread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_k = / { /^m_usize v_v = /,/^m_usize v_k = /s/){1,t/){0,t/; }'
bad_runtime eqread '/^m_opt_bool f_[0-9]*_compare(.*);$/s/m_usize v_tries/m_usize v_depth/'
bad_runtime eqread '1{p;s/.*/#define v_tries v_l/;}'
change_runtime structread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_local = / { /^m_usize v_k = /,/^m_usize v_x = /s/ = 8ULL;/ = 7ULL;/; }' UzCode
change_runtime structread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_local = / { /^m_usize v_k = /,/^m_usize v_x = /s/ = 9ULL;/ = 8ULL;/; }' UzCode
change_runtime structread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_local = / { /^m_usize v_k = /,/^m_usize v_x = /s/ = 10ULL;/ = 9ULL;/; }' UzCode
change_runtime structread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_local = / { /^m_usize v_k = /,/^m_bool v_agree = /s/ = 1ULL;/ = 2ULL;/; }' UzCode
change_runtime structread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_local = / { /^m_usize v_z = /,/^m_usize v_local = /s/ = 10ULL;/ = 9ULL;/; }' UzCode
change_runtime structread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_local = / { /^m_usize v_z = /,/^m_usize v_local = /s/ = 1ULL;/ = 2ULL;/; }' UzCode
bad_runtime structread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_local = / { /^m_usize v_k = /,/^m_usize v_x = /s/ = f_[0-9]*_tag(/ = f_0_tag(/; }'
bad_runtime structread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_local = / { /^m_usize v_k = /,/^m_usize v_x = /s/ = v_v;/ = v_u;/; }'
bad_runtime structread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_local = / { /^m_usize v_k = /,/^if (!/s/!=(m_int)/==(m_int)/; }'
bad_runtime structread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_local = / { /^m_usize v_k = /,/^m_usize v_x = /s/^if (!/if (/; }'
bad_runtime structread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_local = / { /^m_usize v_k = /,/^m_usize v_x = / { / = 8ULL;$/ { n;s/!=(m_int)/==(m_int)/; }; }; }'
bad_runtime structread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_local = / { /^m_usize v_k = /,/^m_usize v_x = / { / = 9ULL;$/ { n;s/!=(m_int)/==(m_int)/; }; }; }'
bad_runtime structread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_local = / { /^m_usize v_k = /,/^m_usize v_x = / { / = 10ULL;$/ { n;s/!=(m_int)/==(m_int)/; }; }; }'
bad_runtime structread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_local = / { /^m_usize v_k = /,/^m_usize v_x = /s/ = 0;$/ = 1;/; }'
bad_runtime structread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_local = / { /^m_usize v_k = /,/^m_usize v_x = /s/){1,t/){0,t/; }'
bad_runtime structread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_local = / { /^m_usize v_k = /,/^m_bool v_agree = /s/ = v_u;/ = v_v;/; }'
bad_runtime structread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_local = / { /^m_usize v_k = /,/^m_bool v_agree = /s/ = f_[0-9]*_first(/ = f_0_first(/; }'
bad_runtime structread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_local = / { /^m_usize v_k = /,/^m_bool v_agree = /s/ = v_y;/ = v_x;/; }'
bad_runtime structread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_local = / { /^m_usize v_k = /,/^m_bool v_agree = /s/ = add(/ = sub(/; }'
bad_runtime structread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_local = / { /^m_usize v_k = /,/^m_bool v_agree = /s/ = v_tries;/ = v_depth;/; }'
bad_runtime structread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_local = / { /^m_usize v_k = /,/^m_bool v_agree = /s/ = f_[0-9]*_compare(/ = f_0_compare(/; }'
bad_runtime structread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_local = / { /^m_usize v_k = /,/^m_bool v_agree = /s/_compare(\(t[0-9_]*\),\(t[0-9_]*\),\(t[0-9_]*\),/_compare(\1,\3,\2,/; }'
bad_runtime structread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_local = / { /^m_usize v_k = /,/^m_bool v_agree = /s/^if(!/if(/; }'
bad_runtime structread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_local = / { /^m_usize v_k = /,/^m_bool v_agree = /s/^return (m_opt_bool ){0}/return (m_opt_bool ){1}/; }'
bad_runtime structread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_local = / { /^m_bool v_agree = /,/^m_usize v_w = /s/ = !/ = /; }'
bad_runtime structread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_local = / { /^m_bool v_agree = /,/^m_usize v_w = /s/ = 0;$/ = 1;/; }'
bad_runtime structread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_local = / { /^m_bool v_agree = /,/^m_usize v_w = /s/){1,t/){0,t/; }'
bad_runtime structread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_local = / { /^m_bool v_agree = /,/^m_usize v_z = /s/ = v_u;/ = v_v;/; }'
bad_runtime structread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_local = / { /^m_bool v_agree = /,/^m_usize v_z = /s/ = v_v;/ = v_u;/; }'
bad_runtime structread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_local = / { /^m_bool v_agree = /,/^m_usize v_z = /s/ = f_[0-9]*_second(/ = f_0_second(/; }'
bad_runtime structread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_local = / { /^m_usize v_z = /,/^m_usize v_local = /s/ = v_k;/ = v_x;/; }'
bad_runtime structread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_local = / { /^m_usize v_z = /,/^m_usize v_local = /s/==(m_int)/!=(m_int)/; }'
bad_runtime structread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_local = / { /^m_usize v_z = /,/^m_usize v_local = /s/ = v_w;/ = v_z;/; }'
bad_runtime structread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_local = / { /^m_usize v_z = /,/^m_usize v_local = /s/ = v_z;/ = v_w;/; }'
bad_runtime structread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_local = / { /^m_usize v_z = /,/^m_usize v_local = /s/ = add(/ = sub(/; }'
bad_runtime structread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_local = / { /^m_usize v_z = /,/^m_usize v_local = /s/ = v_tries;/ = v_depth;/; }'
bad_runtime structread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_local = / { /^m_usize v_z = /,/^m_usize v_local = /s/ = f_[0-9]*_compare(/ = f_0_compare(/; }'
bad_runtime structread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_local = / { /^m_usize v_z = /,/^m_usize v_local = /s/_compare(\(t[0-9_]*\),\(t[0-9_]*\),\(t[0-9_]*\),/_compare(\1,\3,\2,/; }'
bad_runtime structread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_local = / { /^m_usize v_z = /,/^m_usize v_local = /s/^return t[0-9_]*;$/return (m_opt_bool){0};/; }'
bad_runtime structread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_opt_usize f_[0-9]*_rec_type(.*) {$/s/^m_usize v_local = /goto done; m_usize v_local = /'
bad_runtime structread '1{p;s/.*/#define v_agree v_k/;}'
bad_runtime structread '1{p;s/.*/#define v_left v_right/;}'
change_runtime neutralread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_usize v_f = / { / = 10ULL;/,/^m_usize v_f = /s/ = 1ULL;/ = 2ULL;/; }' VzCode
change_runtime neutralread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_usize v_n = / { /^m_usize v_f = /,/^m_usize v_body = /s/ = 9ULL;/ = 8ULL;/; }' VzCode
change_runtime neutralread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_usize v_n = / { /^m_usize v_body = /,/^m_usize v_n = /s/ = 6ULL;/ = 5ULL;/; }' VzCode
change_runtime neutralread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_usize v_rebuilt = / { / = 10ULL;$/ { N;N; / = v_y;$/ { s/ = 10ULL;/ = 9ULL;/; }; }; }' VzCode
change_runtime neutralread '/^m_usize f_[0-9]*_spine(.*) {$/,/^} else {$/s/ = 10ULL;/ = 9ULL;/' VzCode
change_runtime neutralread '/^m_usize v_normal = /,/^if (t[0-9_]*).*{$/s/ = 10ULL;/ = 9ULL;/' VzCode
bad_runtime neutralread '/^m_usize f_[0-9]*_spine(.*);$/s/const //'
bad_runtime neutralread '/^m_usize f_[0-9]*_spine(.*) {$/,/^} else {$/s/ = v_t;/ = v_n;/'
bad_runtime neutralread '/^m_usize f_[0-9]*_spine(.*) {$/,/^} else {$/s/ = v_n;/ = v_t;/'
bad_runtime neutralread '/^m_usize f_[0-9]*_spine(.*) {$/,/^} else {$/s/v_i>=/v_i>/'
bad_runtime neutralread '/^m_usize f_[0-9]*_spine(.*) {$/,/^} else {$/s/!=(m_int)/==(m_int)/'
bad_runtime neutralread '/^m_usize f_[0-9]*_spine(.*) {$/,/^} else {$/ { /^if (t[0-9_]*).*{$/ { n;s/ = 0ULL;/ = 1ULL;/; }; }'
bad_runtime neutralread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_usize v_n = / { /^m_usize v_body = /,/^m_usize v_n = /s/ = v_f;/ = v_y;/; }'
bad_runtime neutralread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_usize v_n = / { /^m_usize v_body = /,/^m_usize v_n = /s/==(m_int)/!=(m_int)/; }'
bad_runtime neutralread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_usize v_rebuilt = / { / = 10ULL;$/ { N;N; / = v_y;$/ { s/ = v_f;/ = v_x;/; }; }; }'
bad_runtime neutralread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_usize v_rebuilt = / { / = 10ULL;$/ { N;N; / = v_y;$/ { s/ = v_y;/ = v_f;/; }; }; }'
bad_runtime neutralread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_usize v_rebuilt = / { / = 10ULL;$/ { N;N; / = v_y;$/ { n;s/ = f_[0-9]*_node(/ = f_0_node(/; }; }; }'
bad_runtime neutralread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_usize v_rebuilt = / { / = 10ULL;$/ { N;N; / = v_y;$/ { n;n;s/^if(!/if(/; }; }; }'
bad_runtime neutralread '/^m_usize v_rebuilt = /,/^m_usize v_op = /s/ = v_rebuilt;/ = v_f;/'
bad_runtime neutralread '/^m_usize v_rebuilt = /,/^m_usize v_op = /s/ = v_f;/ = v_rebuilt;/'
bad_runtime neutralread '/^m_usize v_rebuilt = /,/^m_usize v_op = /s/ = 2ULL;/ = 0ULL;/'
bad_runtime neutralread '/^m_usize v_rebuilt = /,/^m_usize v_op = /s/ = f_[0-9]*_spine(/ = f_0_spine(/'
bad_runtime neutralread '/^m_usize v_op = /,/^m_usize v_elim = /s/ = v_f;/ = v_rebuilt;/'
bad_runtime neutralread '/^m_usize v_op = /,/^m_usize v_elim = /s/ = 4ULL;/ = 0ULL;/'
bad_runtime neutralread '/^m_usize v_elim = /,/^m_bool v_member = /s/ = 3ULL;/ = 0ULL;/'
bad_runtime neutralread '/^m_usize v_elim = /,/^m_bool v_member = /s/ = 4ULL;/ = 0ULL;/'
bad_runtime neutralread '/^m_usize v_elim = /,/^m_bool v_member = /s/ = 5ULL;/ = 0ULL;/'
bad_runtime neutralread '/^m_bool v_member = /,/^m_bool v_product = /s/ = 9ULL;/ = 0ULL;/'
bad_runtime neutralread '/^m_bool v_member = /,/^m_bool v_product = /s/ = 10ULL;/ = 0ULL;/'
bad_runtime neutralread '/^m_bool v_member = /,/^m_bool v_product = /s/ = 11ULL;/ = 0ULL;/'
bad_runtime neutralread '/^m_usize v_elim = /,/^m_bool v_member = /s/ = v_elim;/ = v_op;/'
bad_runtime neutralread '/^m_bool v_member = /,/^m_bool v_product = /s/==(m_int)/!=(m_int)/'
bad_runtime neutralread '/^m_bool v_product = /,/^if (t[0-9_]*).*{$/s/ = v_product;/ = v_member;/'
bad_runtime neutralread '/^m_bool v_product = /,/^if (t[0-9_]*).*{$/s/^if (/if (!/'
bad_runtime neutralread '/^m_usize v_normal = /,/^if (t[0-9_]*).*{$/s/ = v_f;/ = v_y;/'
bad_runtime neutralread '/^m_usize v_normal = /,/^if (t[0-9_]*).*{$/s/==(m_int)/!=(m_int)/'
bad_runtime neutralread '1{p;s/.*/#define v_elim v_op/;}'
bad_runtime neutralread '/^m_usize v_bases = /,/^m_usize t[0-9_]* = v_t;$/ { /^m_usize t[0-9_]* = v_t;$/s/^/v_out = v_y; /; }'
change_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^m_usize v_s = /,/^for(m_usize v_i=/s/ = 0ULL;/ = 1ULL;/; }' XzCode
change_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^m_usize v_s = /,/^for(m_usize v_i=/s/ = 16ULL;/ = 8ULL;/; }' XzCode
change_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^for(m_usize v_i=/,/^v_s = / { / = v_s;$/ { n;n;s/ = 10ULL;/ = 9ULL;/; }; }; }' XzCode
change_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^for(m_usize v_i=/,/^v_s = / { / = v_t;$/ { n;n;s/ = 10ULL;/ = 9ULL;/; }; }; }' XzCode
change_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^m_usize v_other = /,/^v_x = / { / = v_depth;$/ { n;s/ = 1ULL;/ = 2ULL;/; }; }; }' XzCode
change_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^m_usize v_other = /,/^v_x = / { / = v_tries;$/ { n;s/ = 1ULL;/ = 2ULL;/; }; }; }' XzCode
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^m_usize v_s = /,/^for(m_usize v_i=/s/^m_usize v_s = t[0-9_]*;/m_usize v_s = v_r;/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^m_usize v_s = /,/^for(m_usize v_i=/s/ = v_r;/ = v_l;/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^m_usize v_s = /,/^for(m_usize v_i=/s/ = 16ULL;/ = 016ULL;/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^for(m_usize v_i=/,/^v_s = /s/v_i++/v_i--/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^for(m_usize v_i=/,/^v_s = /s/v_i>=/v_i>/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^for(m_usize v_i=/,/^v_s = /s/)break;/)continue;/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^for(m_usize v_i=/,/^v_s = /s/_tag(/_first(/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^for(m_usize v_i=/,/^v_s = /s/^if (!/if (/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^for(m_usize v_i=/,/^v_s = /s/!=(m_int)/==(m_int)/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^for(m_usize v_i=/,/^v_s = /s/^break;/return (m_opt_bool){0};/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^for(m_usize v_i=/,/^v_s = /s/^v_s = t[0-9_]*;/v_s = v_t;/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^for(m_usize v_i=/,/^v_s = /s/_first(/_second(/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^v_s = /,/^v_t = /s/ = v_t;/ = v_s;/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^v_s = /,/^v_t = /s/_first(/_second(/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^v_s = /,/^v_t = /s/^v_t = t[0-9_]*;/v_t = v_s;/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^v_t = /,/^m_usize v_x = /s/==(m_int)/!=(m_int)/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^v_t = /,/^m_usize v_x = /s/^break;/return (m_opt_bool){0};/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^v_t = /,/^m_usize v_x = /s/ = v_l;/ = v_s;/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^m_usize v_x = /,/^m_usize v_arg = /s/ = v_r;/ = v_t;/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^m_usize v_x = /,/^m_usize v_arg = /s/entered = 0/entered = 1/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^m_usize v_x = /,/^m_usize v_arg = /s/for (;;)/for (;0;)/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^m_usize v_x = /,/^m_usize v_arg = /s/ = v_s;/ = v_t;/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^m_usize v_x = /,/^m_usize v_arg = /s/!=(m_int)/==(m_int)/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^m_usize v_x = /,/^m_usize v_arg = /s/^if (!/if (/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^m_usize v_x = /,/^m_usize v_arg = /s/_second(/_first(/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^m_usize v_arg = /,/^m_usize v_other = /s/ = v_y;/ = v_x;/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^m_usize v_arg = /,/^m_usize v_other = /s/_second(/_first(/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^m_usize v_other = /,/^v_x = /s/ = v_arg;/ = v_other;/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^m_usize v_other = /,/^v_x = /s/ = v_other;/ = v_arg;/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^m_usize v_other = /,/^v_x = /s/ = add(/ = sub(/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^m_usize v_other = /,/^v_x = /s/ = sub(/ = add(/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^m_usize v_other = /,/^v_x = /s/ = v_tries;/ = v_depth;/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^m_usize v_other = /,/^v_x = /s/ = f_[0-9]*_compare(/ = f_0_compare(/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^m_usize v_other = /,/^v_x = /s/_compare(\(t[0-9_]*\),\(t[0-9_]*\),\(t[0-9_]*\),\([t0-9_]*\),\([t0-9_]*\))/_compare(\1,\2,\3,\5,\4)/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^m_usize v_other = /,/^v_x = /s/^if(!/if(/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^m_usize v_other = /,/^v_x = /s/){0};/){1};/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^m_usize v_other = /,/^v_x = /s/ = !/ = /; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^m_usize v_other = /,/^v_x = /s/^break;/return (m_opt_bool){0};/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^m_usize v_other = /,/^v_x = /s/_first(/_second(/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^m_usize v_other = /,/^v_x = /s/^v_x = t[0-9_]*;/v_x = v_y;/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^v_x = /,/^v_y = /s/ = v_y;/ = v_x;/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^v_x = /,/^v_y = /s/_first(/_second(/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^v_x = /,/^v_y = /s/^v_y = t[0-9_]*;/v_y = v_x;/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^v_y = /,/^m_usize v_u = /s/ = v_x;/ = v_y;/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^v_y = /,/^m_usize v_u = /s/ = v_s;/ = v_t;/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^v_y = /,/^m_usize v_u = /s/==(m_int)/!=(m_int)/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^v_y = /,/^m_usize v_u = /s/ = 1;$/ = 0;/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_usize v_u = / { /^v_y = /,/^m_usize v_u = /s/){1,t/){0,t/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_opt_usize f_[0-9]*_rec_type(.*) {$/ { /^m_usize v_local = /,/^m_opt_usize f_[0-9]*_rec_type(.*) {$/s/ = v_w;/ = v_z;/; }'
bad_runtime specread '/^m_opt_bool f_[0-9]*_compare(.*) {$/,/^m_opt_usize f_[0-9]*_rec_type(.*) {$/ { /^m_usize v_local = /,/^m_opt_usize f_[0-9]*_rec_type(.*) {$/s/ = v_right;/ = v_left;/; }'
bad_runtime specread '1{p;s/.*/#define v_other v_arg/;}'
bad_runtime specread '1{p;s/.*/#define previous entered/;}'
change_runtime freshread '/^m_opt_usize f_[0-9]*_fresh(.*) {$/,/^}$/s/ = 1ULL;/ = 2ULL;/' ZzCode
bad_runtime freshread '/^m_opt_usize f_[0-9]*_fresh(.*) {$/,/^}$/s/m_usize v_ty)/m_bool v_ty)/'
bad_runtime freshread '/^m_opt_usize f_[0-9]*_fresh(.*) {$/,/^}$/{ /^m_record_[0-9]* prior_v_a = / { n; s/field_fresh/field_budget/; }; }'
bad_runtime freshread '/^m_opt_usize f_[0-9]*_fresh(.*) {$/,/^}$/s/ = 1ULL;/ = 01ULL;/'
bad_runtime freshread '/^m_opt_usize f_[0-9]*_fresh(.*) {$/,/^}$/{ /^v_a->field_fresh = add(/d; }'
bad_runtime freshread '/^m_opt_usize f_[0-9]*_fresh(.*) {$/,/^}$/s/^v_a->field_fresh = add(/v_a->field_budget = add(/'
bad_runtime freshread '/^m_opt_usize f_[0-9]*_fresh(.*) {$/,/^}$/s/= add(/= sub(/'
bad_runtime freshread '/^m_opt_usize f_[0-9]*_fresh(.*) {$/,/^}$/s/= add(\(t[0-9_]*\),t[0-9_]*,/= add(\1,\1,/'
bad_runtime freshread '/^m_opt_usize f_[0-9]*_fresh(.*) {$/,/^}$/s/UINT64_MAX/UINT32_MAX/'
bad_runtime freshread '/^m_opt_usize f_[0-9]*_fresh(.*) {$/,/^}$/{ /^v_a->field_fresh = add(/ { h; d; }; /^m_usize v_id = /G; }'
bad_runtime freshread '/^m_opt_usize f_[0-9]*_fresh(.*) {$/,/^}$/{ /^v_a->field_fresh = add(/ { n; s/v_a->field_fresh/prior_v_a.field_fresh/; }; }'
bad_runtime freshread '/^m_opt_usize f_[0-9]*_fresh(.*) {$/,/^}$/s/^m_usize v_id = t[0-9_]*;/m_usize v_id = v_ty;/'
bad_runtime freshread '/^m_opt_usize f_[0-9]*_fresh(.*) {$/,/^}$/s/ = v_a;/ = \&prior_v_a;/'
bad_runtime freshread '/^m_opt_usize f_[0-9]*_fresh(.*) {$/,/^}$/s/ = v_k;/ = v_ty;/'
bad_runtime freshread '/^m_opt_usize f_[0-9]*_fresh(.*) {$/,/^}$/s/ = v_id;/ = v_k;/'
bad_runtime freshread '/^m_opt_usize f_[0-9]*_fresh(.*) {$/,/^}$/s/ = v_ty;/ = v_id;/'
bad_runtime freshread '/^m_opt_usize f_[0-9]*_fresh(.*) {$/,/^}$/s/f_[0-9]*_node(/f_999999_node(/'
bad_runtime freshread '/^m_opt_usize f_[0-9]*_fresh(.*) {$/,/^}$/s/\(_node(t[0-9_]*,t[0-9_]*,\)\(t[0-9_]*\),\(t[0-9_]*\));/\1\3,\2);/'
bad_runtime freshread '/^m_opt_usize f_[0-9]*_fresh(.*) {$/,/^}$/s/^return t[0-9_]*;/return (m_opt_usize){0};/'
bad_runtime freshread '1{p;s/.*/#define v_id v_ty/;}'
bad_runtime appdispatch '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^m_usize v_ft = / { /^m_usize t[0-9_]* = v_k;$/ { n; s/ = 4ULL;/ = 10ULL;/; }; }'
bad_runtime appdispatch '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^m_usize v_ft = / { /^m_usize t[0-9_]* = v_k;$/ { n; s/ = 5ULL;/ = 10ULL;/; }; }'
bad_runtime appdispatch '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^m_usize v_ft = / { /^m_usize t[0-9_]* = v_k;$/ { n; s/ = 6ULL;/ = 10ULL;/; }; }'
bad_runtime appdispatch '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^m_usize v_ft = / { /^m_usize t[0-9_]* = v_k;$/ { n; s/ = 7ULL;/ = 10ULL;/; }; }'
bad_runtime appdispatch '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^m_usize v_ft = / { /^m_usize t[0-9_]* = v_k;$/ { n; s/ = 10ULL;/ = 9ULL;/; }; }'
bad_runtime appdispatch '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^m_usize v_ft = / { /^m_usize t[0-9_]* = v_k;$/ { n; s/ = 13ULL;/ = 10ULL;/; }; }'
bad_runtime appdispatch '/ = word(WORDS(v_a->field_rules),/,/^m_usize v_ft = / { /^m_usize t[0-9_]* = v_k;$/ { n; / = 7ULL;/ { n; s/==(m_int)/!=(m_int)/; }; }; }'
bad_runtime appdispatch '/ = word(WORDS(v_a->field_rules),/,/^m_usize v_ft = / { /^m_usize t[0-9_]* = v_k;$/ { n; s/^\(m_usize .* = 7ULL;\)/v_y = v_x; \1/; }; }'
bad_runtime appdispatch '/^m_usize v_abstraction = /,/^m_usize .* = v_out;$/ { /^return t[0-9_]*;$/ { n;n;n;n; s/^}/v_out = v_y; }/; }; }'
bad_runtime appdispatch '/^m_usize v_inferred = /,/^v_out = /s/ = v_inferred;/ = v_arg;/'
bad_runtime appdispatch '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^m_usize v_inferred = /s/ = f_[0-9]*_equal(/ = f_0_first(/'
bad_runtime appdispatch '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^m_usize v_inferred = / { / = f_[0-9]*_equal(/p; }'
change_runtime appread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^m_usize v_inferred = / { / = 10ULL;/,/^m_usize v_inferred = / { s/ = 10ULL;/ = 11ULL;/; }; }' SzCode
change_runtime appread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^m_usize v_inferred = / { / = 10ULL;/,/^m_usize v_inferred = / { / = v_x;/,/^m_usize v_ft = /s/ = 1ULL;/ = 2ULL;/; }; }' SzCode
change_runtime appread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^m_usize v_inferred = / { / = 10ULL;/,/^m_usize v_inferred = / { /^m_usize v_ft = /,/^m_usize v_f = /s/ = 0ULL;/ = 1ULL;/; }; }' SzCode
change_runtime appread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^m_usize v_inferred = / { / = 10ULL;/,/^m_usize v_inferred = / { s/ = 8ULL;/ = 9ULL;/; }; }' SzCode
change_runtime appread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^m_usize v_inferred = / { / = 10ULL;/,/^m_usize v_inferred = / { /^m_usize v_body = /,/^m_usize v_arg = /s/ = 1ULL;/ = 2ULL;/; }; }' SzCode
change_runtime appread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^m_usize v_inferred = / { / = 10ULL;/,/^m_usize v_inferred = / { /^m_usize v_arg = /,/^m_bool v_ok = /s/ = 0ULL;/ = 1ULL;/; }; }' SzCode
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^m_usize v_inferred = / { / = 10ULL;/,/^m_usize v_inferred = / { / = v_x;/,/^m_usize v_ft = /s/ = v_depth;/ = v_y;/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^m_usize v_inferred = / { / = 10ULL;/,/^m_usize v_inferred = / { s/ = v_x;/ = v_y;/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^m_usize v_inferred = / { / = 10ULL;/,/^m_usize v_inferred = / { / = v_x;/,/^m_usize v_ft = /s/ = f_[0-9]*_synth(/ = f_0_synth(/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^m_usize v_inferred = / { / = 10ULL;/,/^m_usize v_inferred = / { s/ = v_ft;/ = v_t;/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^m_usize v_inferred = / { / = 10ULL;/,/^m_usize v_inferred = / { s/ = f_[0-9]*_head(/ = f_0_head(/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^m_usize v_inferred = / { / = 10ULL;/,/^m_usize v_inferred = / { s/ = f_[0-9]*_tag(/ = f_0_first(/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^m_usize v_inferred = / { / = 10ULL;/,/^m_usize v_inferred = / { s/!=(m_int)/==(m_int)/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^m_usize v_inferred = / { / = 10ULL;/,/^m_usize v_inferred = / { s/ = f_[0-9]*_first(/ = f_0_second(/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^m_usize v_inferred = / { / = 10ULL;/,/^m_usize v_inferred = / { s/ = f_[0-9]*_second(/ = f_0_first(/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^m_usize v_inferred = / { / = 10ULL;/,/^m_usize v_inferred = / { s/ = v_f;/ = v_ft;/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^m_usize v_inferred = / { / = 10ULL;/,/^m_usize v_inferred = / { /^m_usize v_body = /,/^m_usize v_arg = /s/ = v_y;/ = v_x;/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^m_usize v_inferred = / { / = 10ULL;/,/^m_usize v_inferred = / { /^m_usize v_body = /,/^m_usize v_arg = /s/ = v_depth;/ = v_t;/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^m_usize v_inferred = / { / = 10ULL;/,/^m_usize v_inferred = / { /^m_usize v_body = /,/^m_usize v_arg = /s/ = f_[0-9]*_synth(/ = f_0_synth(/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^m_usize v_inferred = / { / = 10ULL;/,/^m_usize v_inferred = / { /^m_usize v_arg = /,/^m_bool v_ok = /s/ = v_domain;/ = v_body;/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^m_usize v_inferred = / { / = 10ULL;/,/^m_usize v_inferred = / { /^m_usize v_arg = /,/^m_bool v_ok = /s/ = v_arg;/ = v_y;/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^m_usize v_inferred = / { / = 10ULL;/,/^m_usize v_inferred = / { s/ = f_[0-9]*_equal(/ = f_0_equal(/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^m_usize v_inferred = / { / = 10ULL;/,/^m_usize v_inferred = / { s/_equal(\(t[0-9_]*\),\(t[0-9_]*\),\(t[0-9_]*\),/_equal(\1,\3,\2,/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^m_usize v_inferred = / { / = 10ULL;/,/^m_usize v_inferred = / { /^m_usize v_arg = /,/^m_bool v_ok = /s/^if(!/if(/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^m_usize v_inferred = / { / = 10ULL;/,/^m_usize v_inferred = / { s/ = !t/ = t/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^m_usize v_inferred = / { / = 10ULL;/,/^m_usize v_inferred = / { s/field_want/field_got/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^m_usize v_inferred = / { / = 10ULL;/,/^m_usize v_inferred = / { s/field_site/field_want/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^m_usize v_inferred = / { / = 10ULL;/,/^m_usize v_inferred = / { s/ = v_body;/ = v_domain;/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^m_usize v_inferred = / { / = 10ULL;/,/^m_usize v_inferred = / { / = v_body;/,/^m_usize v_inferred = /s/ = v_y;/ = v_arg;/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^m_usize v_inferred = / { / = 10ULL;/,/^m_usize v_inferred = / { s/ = f_[0-9]*_open_body(/ = f_0_synth(/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^m_usize v_inferred = / { / = 10ULL;/,/^m_usize v_inferred = / { / = v_body;/,/^m_usize v_inferred = /s/^if(!/if(/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^m_usize v_inferred = / { / = 10ULL;/,/^m_usize v_inferred = / { / = v_ft;/,/^m_usize v_f = /s/^if(!/if(/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^m_usize v_inferred = / { / = 10ULL;/,/^m_usize v_inferred = / { / = v_x;/,/^m_usize v_ft = /s/^if(!/if(/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^m_usize v_inferred = / { / = 10ULL;/,/^m_usize v_inferred = / { /^m_usize v_body = /,/^m_usize v_arg = /s/^if(!/if(/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^m_usize v_inferred = / { / = 10ULL;/,/^m_usize v_inferred = / { / = v_ok;/p; }; }'
bad_runtime headread '/^m_usize v_inferred = /,/^v_out = /s/ = v_inferred;/ = v_y;/'
bad_runtime headread '1{p;s/.*/#define v_domain v_arg/;}'
bad_runtime headread '/^m_opt_bool f_[0-9]*_equal(.*);$/s/m_usize v_l/m_usize v_x/'
bad_runtime headread '/^m_opt_bool f_[0-9]*_equal(.*) {$/s/m_opt_bool/m_opt_usize/'
change_runtime betaread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_usize v_f = / { / = 10ULL;/,/^m_usize v_f = /s/ = 1ULL;/ = 2ULL;/; }' NzCode
change_runtime betaread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_opt_bool f_[0-9]*_equal(.*) {$/ { /^m_usize v_f = /,/^v_out = / { /^m_usize v_f = /,/^if (/s/ = 9ULL;/ = 8ULL;/; }; }' NzCode
change_runtime betaread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_opt_bool f_[0-9]*_equal(.*) {$/ { /^m_usize v_f = /,/^v_out = / { /^m_usize v_z = /,/^v_out = /s/ = 1ULL;/ = 0ULL;/; }; }' NzCode
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_usize v_f = / { / = 10ULL;/,/^m_usize v_f = /s/ = v_x;/ = v_y;/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_usize v_f = / { / = 10ULL;/,/^m_usize v_f = /s/add(\(t[0-9_]*\),t[0-9_]*/add(\1,\1/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_usize v_f = / { / = 10ULL;/,/^m_usize v_f = /s/ = f_[0-9]*_head(/ = f_0_head(/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_usize v_f = / { / = 10ULL;/,/^m_usize v_f = /s/_head(\(t[0-9_]*\),\(t[0-9_]*\),\(t[0-9_]*\))/_head(\1,\3,\2)/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_usize v_f = / { / = 10ULL;/,/^m_usize v_f = /s/if(!/if(/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_opt_bool f_[0-9]*_equal(.*) {$/ { /^m_usize v_f = /,/^v_out = / { /^m_usize v_f = /,/^if (/s/ = v_f;/ = v_x;/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_opt_bool f_[0-9]*_equal(.*) {$/ { /^m_usize v_f = /,/^v_out = / { /^m_usize v_f = /,/^if (/s/ = f_[0-9]*_tag(/ = f_0_tag(/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_opt_bool f_[0-9]*_equal(.*) {$/ { /^m_usize v_f = /,/^v_out = / { /^m_usize v_f = /,/^if (/s/==(m_int)/!=(m_int)/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_opt_bool f_[0-9]*_equal(.*) {$/ { /^m_usize v_f = /,/^v_out = / { /^m_usize v_f = /,/^if (/s/^if (/if (!/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_opt_bool f_[0-9]*_equal(.*) {$/ { /^m_usize v_f = /,/^v_out = / { /^if (/,/^m_usize v_body = /s/ = v_f;/ = v_x;/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_opt_bool f_[0-9]*_equal(.*) {$/ { /^m_usize v_f = /,/^v_out = / { /^if (/,/^m_usize v_body = /s/ = f_[0-9]*_second(/ = f_0_second(/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_opt_bool f_[0-9]*_equal(.*) {$/ { /^m_usize v_f = /,/^v_out = / { /^m_usize v_body = /,/^m_usize v_z = /s/ = v_body;/ = v_f;/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_opt_bool f_[0-9]*_equal(.*) {$/ { /^m_usize v_f = /,/^v_out = / { /^m_usize v_body = /,/^m_usize v_z = /s/ = v_y;/ = v_x;/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_opt_bool f_[0-9]*_equal(.*) {$/ { /^m_usize v_f = /,/^v_out = / { /^m_usize v_body = /,/^m_usize v_z = /s/_open_body(\(t[0-9_]*\),\(t[0-9_]*\),\(t[0-9_]*\))/_open_body(\1,\3,\2)/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_opt_bool f_[0-9]*_equal(.*) {$/ { /^m_usize v_f = /,/^v_out = / { /^m_usize v_body = /,/^m_usize v_z = /s/if(!/if(/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_opt_bool f_[0-9]*_equal(.*) {$/ { /^m_usize v_f = /,/^v_out = / { /^m_usize v_body = /,/^m_usize v_z = /s/^m_usize v_z = t[0-9_]*.value;/m_usize v_z = v_f;/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_opt_bool f_[0-9]*_equal(.*) {$/ { /^m_usize v_f = /,/^v_out = / { /^m_usize v_z = /,/^v_out = /s/ = v_z;/ = v_x;/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_opt_bool f_[0-9]*_equal(.*) {$/ { /^m_usize v_f = /,/^v_out = / { /^m_usize v_z = /,/^v_out = /s/add(t[0-9_]*,\(t[0-9_]*\)/add(\1,\1/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_opt_bool f_[0-9]*_equal(.*) {$/ { /^m_usize v_f = /,/^v_out = / { /^m_usize v_z = /,/^v_out = /s/ = f_[0-9]*_head(/ = f_0_head(/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_opt_bool f_[0-9]*_equal(.*) {$/ { /^m_usize v_f = /,/^v_out = / { /^m_usize v_z = /,/^v_out = /s/if(!/if(/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_opt_bool f_[0-9]*_equal(.*) {$/ { /^m_usize v_f = /,/^v_out = / { /^m_usize v_z = /,/^v_out = /s/ = v_r;/ = v_f;/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_opt_bool f_[0-9]*_equal(.*) {$/ { /^m_usize v_f = /,/^v_out = / { /^m_usize v_z = /,/^v_out = /s/^v_out = t[0-9_]*;/v_out = v_x;/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_opt_bool f_[0-9]*_equal(.*) {$/ { /^m_usize v_f = /,/^v_out = / { /^m_usize v_z = /,/^v_out = / { / = v_depth;/p; }; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_opt_bool f_[0-9]*_equal(.*) {$/ { /^m_usize v_f = /,/ = 6ULL;/ { /^v_out = /,/ = 6ULL;/s/ = v_f;/ = v_f; goto jump;/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_opt_bool f_[0-9]*_equal(.*) {$/ { /^m_usize v_f = /,/ = 6ULL;/ { /^v_out = /,/ = 6ULL;/s/ = v_f;/ = v_f; {]/; }; }'
bad_runtime headread '1{p;s/.*/#define v_f v_y/;}'
change_runtime closeread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/s/ = 4ULL;/ = 3ULL;/' LzCode
change_runtime closeread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/ { / = 4ULL;/,/ = 3ULL;/s/ = 2ULL;/ = 1ULL;/; }' LzCode
change_runtime closeread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/ { / = 4ULL;/,/ = 3ULL;/s/ = 0ULL;/ = 1ULL;/; }' LzCode
change_runtime closeread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^void f_[0-9]*_skip(.*) {$/ { / = v_local;/ { n; s/ = 0ULL;/ = 1ULL;/; }; }' LzCode
change_runtime closeread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^void f_[0-9]*_skip(.*) {$/ { / = v_btype;/,/^m_usize v_abstraction = /s/ = 1;/ = 0;/; }' LzCode
change_runtime closeread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^void f_[0-9]*_skip(.*) {$/ { / = v_btype;/,/^m_usize v_abstraction = /s/ = 4096ULL;/ = 2048ULL;/; }' LzCode
change_runtime closeread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^void f_[0-9]*_skip(.*) {$/ { /^m_usize v_abstraction = /,/^v_out = /s/ = 8ULL;/ = 9ULL;/; }' LzCode
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/ { / = 4ULL;/,/ = 3ULL;/s/ = add(/ = sub(/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/ { / = 4ULL;/,/ = 3ULL;/s/WORDS(v_a->field_data)/WORDS(v_a->field_rules)/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/ { / = 4ULL;/,/ = 3ULL;/s/ = f_[0-9]*_first(/ = f_0_first(/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/ { / = 4ULL;/,/ = 3ULL;/s/ = v_arg;/ = v_t;/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/ { / = 4ULL;/,/ = 3ULL;/s/<(m_int)/<=(m_int)/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/ { / = 4ULL;/,/ = 3ULL;/s/==(m_int)/!=(m_int)/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/ { / = 4ULL;/,/ = 3ULL;/s/ = v_depth;/ = v_fuel;/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/ { / = 4ULL;/,/ = 3ULL;/s/ = f_[0-9]*_node(/ = f_0_node(/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/ { / = 4ULL;/,/ = 3ULL;/s/_node(\(t[0-9_]*\),\(t[0-9_]*\),\(t[0-9_]*\),\(t[0-9_]*\))/_node(\1,\3,\2,\4)/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/ { / = f_[0-9]*_node(/ { n; s/^return t[0-9_]*;/return (m_opt_usize){0};/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*);$/p'
bad_runtime headread '/^m_opt_usize f_[0-9]*_fresh(.*);$/p'
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^void f_[0-9]*_skip(.*) {$/s/ = f_[0-9]*_fresh(/ = f_0_fresh(/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^void f_[0-9]*_skip(.*) {$/ { / = f_[0-9]*_fresh(/,/^m_usize v_btype = /s/ = v_body;/ = v_x;/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^void f_[0-9]*_skip(.*) {$/ { /^m_usize v_btype = /,/ = v_btype;/s/==(m_int)/!=(m_int)/; }'
bad_runtime headread '/^m_usize v_btype = /,/^m_usize v_v = /s/ = v_btype;/ = v_atype;/'
bad_runtime headread '/^m_usize v_btype = /,/^m_usize v_v = /s/ = f_[0-9]*_sort_of(/ = f_0_head(/'
bad_runtime headread '/^m_usize v_btype = /,/^m_usize v_v = /s/_sort_of(\(t[0-9_]*\),\(t[0-9_]*\))/_sort_of(\1,\1)/'
bad_runtime headread '/^m_usize v_btype = /,/^m_usize v_v = /s/^if(!/if(/'
bad_runtime headread '/^m_usize v_btype = /,/^m_usize v_v = /s/^m_usize v_v = .*;/m_usize v_v = v_u;/'
bad_runtime headread '/^m_usize v_btype = /,/^m_usize v_w = / { /^m_usize v_v = /,/^if (/s/ = v_v;/ = v_u;/; }'
bad_runtime headread '/^m_usize v_btype = /,/^m_usize v_w = /s/ = 0ULL;/ = 1ULL;/'
bad_runtime headread '/^m_usize v_btype = /,/^m_usize v_w = /s/!=(m_int)/==(m_int)/'
bad_runtime headread '/^m_usize v_btype = /,/^m_usize v_w = / { /^m_usize v_v = /,/^m_usize v_w = /s/^if (/if (!/; }'
bad_runtime headread '/^m_usize v_btype = /,/^m_usize v_w = / { /^if (/,/^}/s/ = v_u;/ = v_v;/; }'
bad_runtime headread '/^m_usize v_btype = /,/^m_usize v_w = / { /!=(m_int)/,/>(m_int)/s/ = v_v;/ = v_u;/; }'
bad_runtime headread '/^m_usize v_btype = /,/^m_usize v_w = /s/>(m_int)/>=(m_int)/'
bad_runtime headread '/^m_usize v_btype = /,/^m_usize v_w = /s/(m_int)\(t[0-9_]*\)>(m_int)\(t[0-9_]*\)/(m_int)\2>(m_int)\1/'
bad_runtime headread '/^m_usize v_btype = /,/^m_usize v_w = / { /^if (/,/^}/s/^\(t[0-9_]*\) = t[0-9_]*;/\1 = \1;/; }'
bad_runtime headread '/^m_usize v_btype = /,/^m_usize v_w = /s/^if(t/if(!t/'
bad_runtime headread '/^m_usize v_btype = /,/^m_usize v_w = / { /^if(t/,/^}else{/s/ = v_u;/ = v_v;/; }'
bad_runtime headread '/^m_usize v_btype = /,/^m_usize v_w = / { /^}else{/,/^}/s/ = v_v;/ = v_u;/; }'
bad_runtime headread '/^m_usize v_btype = /,/^m_usize v_w = /s/^m_usize v_w = .*;/m_usize v_w = v_v;/'
bad_runtime headread '/^m_usize v_btype = /,/^v_out = /s/ = 1ULL;/ = 8ULL;/'
bad_runtime headread '/^m_usize v_btype = /,/^v_out = /s/ = v_w;/ = v_v;/'
bad_runtime headread '/^m_usize v_btype = /,/^v_out = / { /^m_usize v_w = /,/^v_out = /s/ = 0ULL;/ = 1ULL;/; }'
bad_runtime headread '/^m_usize v_btype = /,/^v_out = /s/ = f_[0-9]*_node(/ = f_0_node(/'
bad_runtime headread '/^m_usize v_btype = /,/^v_out = /s/_node(\(t[0-9_]*\),\(t[0-9_]*\),\(t[0-9_]*\),\(t[0-9_]*\))/_node(\1,\2,\4,\3)/'
bad_runtime headread '/^m_usize v_btype = /,/^v_out = / { /^m_usize v_w = /,/^v_out = /s/^if(!/if(/; }'
bad_runtime headread '/^m_usize v_btype = /,/^v_out = /s/ = v_s;/ = v_w;/'
bad_runtime headread '/^m_usize v_btype = /,/^v_out = /s/^v_out = .*;/v_out = v_btype;/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^void f_[0-9]*_skip(.*) {$/ { / = f_[0-9]*_replace(/p; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^void f_[0-9]*_skip(.*) {$/ { / = f_[0-9]*_replace(/s/^/#define hidden 1 \/\/ /; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^void f_[0-9]*_skip(.*) {$/ { / = v_btype;/,/^m_usize v_abstraction = /s/ = v_local;/ = v_x;/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^void f_[0-9]*_skip(.*) {$/ { / = v_btype;/,/^m_usize v_abstraction = /s/ = v_btype;/ = v_atype;/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^void f_[0-9]*_skip(.*) {$/ { / = v_btype;/,/^m_usize v_abstraction = /s/ = 1;/ = 2;/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^void f_[0-9]*_skip(.*) {$/ { / = v_btype;/,/^m_usize v_abstraction = /s/ = f_[0-9]*_replace(/ = f_0_replace(/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^void f_[0-9]*_skip(.*) {$/ { / = v_btype;/,/^m_usize v_abstraction = /s/_replace(\(t[0-9_]*\),\(t[0-9_]*\),\(t[0-9_]*\),/_replace(\1,\3,\2,/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^void f_[0-9]*_skip(.*) {$/ { / = f_[0-9]*_replace(/ { n; s/if(!/if(/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^void f_[0-9]*_skip(.*) {$/ { /^m_usize v_abstraction = /,/^v_out = /s/ = f_[0-9]*_node(/ = f_0_node(/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^void f_[0-9]*_skip(.*) {$/ { /^m_usize v_abstraction = /,/^v_out = /s/ = v_x;/ = v_y;/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^void f_[0-9]*_skip(.*) {$/ { /^m_usize v_abstraction = /,/^v_out = /s/ = v_abstraction;/ = v_btype;/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^void f_[0-9]*_skip(.*) {$/ { /^m_usize v_abstraction = /,/^v_out = /s/if(!/if(/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^void f_[0-9]*_skip(.*) {$/ { /^m_usize v_abstraction = /,/^v_out = /s/^v_out = t[0-9_]*;/v_out = v_x;/; }'
bad_runtime headread '1{p;s/.*/#define v_abstraction v_y/;}'
change_runtime replread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^v_a->field_budget = sub(/ { / = v_a->field_budget;/ { n; s/ = 0ULL;/ = 1ULL;/; }; }' RzCode
change_runtime replread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^v_a->field_budget = sub(/ { / = v_fuel;/ { n; s/ = 0ULL;/ = 1ULL;/; }; }' RzCode
change_runtime replread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^v_a->field_budget = sub(/s/ = 1ULL;/ = 2ULL;/' RzCode
change_runtime replread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/s/ = 3ULL;/ = 4ULL;/' RzCode
change_runtime replread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/ { /<=(m_int)/,$s/ = 2ULL;/ = 1ULL;/; }' RzCode
change_runtime replread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/s/ = 8ULL;/ = 9ULL;/' RzCode
change_runtime replread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/s/ = 9ULL;/ = 8ULL;/' RzCode
change_runtime replread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_usize v_y = /s/ = 10ULL;/ = 11ULL;/' RzCode
change_runtime replread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/s/ = 11ULL;/ = 10ULL;/' RzCode
change_runtime replread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/ { /^m_usize v_y = /,$s/ = 10ULL;/ = 9ULL;/; }' RzCode
change_runtime replread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/ { /^m_usize v_y = /,/^m_usize v_next = /s/ = 1ULL;/ = 0ULL;/; }' RzCode
change_runtime replread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/ { /^m_usize v_next = /,/^m_usize v_u = /s/ = 1ULL;/ = 0ULL;/; }' RzCode
change_runtime replread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/ { /^m_usize v_u = /,/^m_usize v_v = /s/ = 1ULL;/ = 2ULL;/; }' RzCode
bad_runtime headread '/^m_opt_usize f_[0-9]*_node(.*);$/p'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^v_a->field_budget = sub(/s/==(m_int)/!=(m_int)/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^v_a->field_budget = sub(/s/if (!/if (/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^v_a->field_budget = sub(/s/ = v_fuel;/ = v_depth;/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^v_a->field_budget = sub(/s/ = sub(/ = add(/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^v_a->field_budget = sub(/s/(m_opt_usize ){0}/(m_opt_usize ){1,v_t}/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_usize v_y = / { / = v_close;/ { n; s/if (/if (!/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_usize v_y = / { / = 4ULL;/s/^/#define hidden 1 \/\/ /; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_usize v_y = / { / = 4ULL;/s/^/goto hidden; /; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/s/ = f_[0-9]*_tag(/ = f_0_tag(/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/s/ = f_[0-9]*_second(/ = f_0_second(/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/ { / = 3ULL;/,/ = 8ULL;/s/ = add(/ = sub(/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/ { / = 3ULL;/,/ = 8ULL;/s/WORDS(v_a->field_data)/WORDS(v_a->field_rules)/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/s/<=(m_int)/<(m_int)/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/ { / = 3ULL;/,/ = 8ULL;/s/ = v_t;/ = v_arg;/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/ { / = 3ULL;/,/ = 8ULL;/s/ = v_arg;/ = v_t;/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/ { / = 3ULL;/,/ = 8ULL;/s/ = v_depth;/ = v_fuel;/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/ { / = 3ULL;/,/ = 8ULL;/s/==(m_int)/!=(m_int)/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/ { / = 8ULL;/,/^m_usize v_y = /s/!=(m_int)/==(m_int)/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/ { / = 8ULL;/,/^m_usize v_y = /s/ = v_t;/ = v_arg;/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/ { /^m_usize v_y = /,/^m_usize v_next = /s/==(m_int)/!=(m_int)/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/ { /^m_usize v_y = /,/^m_usize v_next = /s/ = add(/ = sub(/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/ { /^m_usize v_next = /,/^m_usize v_u = /s/ = v_depth;/ = v_next;/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/ { /^m_usize v_u = /,/^m_usize v_v = /s/ = v_next;/ = v_depth;/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/ { /^m_usize v_next = /,/^m_usize v_u = /s/ = v_x;/ = v_y;/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/ { /^m_usize v_u = /,/^m_usize v_v = /s/ = v_y;/ = v_x;/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/ { /^m_usize v_next = /,/^m_usize v_u = /s/ = v_close;/ = 1;/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/ { /^m_usize v_u = /,/^m_usize v_v = /s/ = sub(/ = add(/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/ { /^m_usize v_next = /,/^m_usize v_u = /s/_replace(\(t[0-9_]*\),\(t[0-9_]*\),\(t[0-9_]*\),/_replace(\1,\3,\2,/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/ { /^m_usize v_u = /,/^m_usize v_v = /s/if(!/if(/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/ { /^m_usize v_next = /,/^m_usize v_u = /s/if(!/if(/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/ { /^m_usize v_u = /,/^m_usize v_v = /s/(m_opt_usize ){0}/(m_opt_usize ){1,v_t}/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/ { /^m_usize v_v = /,$s/==(m_int)/!=(m_int)/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/ { /^m_usize v_v = /,$s/ = v_x;/ = v_y;/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/ { /^m_usize v_v = /,$s/ = v_t;/ = v_arg;/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/ { /^m_usize v_v = /,$s/ = f_[0-9]*_node(/ = f_0_node(/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/ { /^m_usize v_v = /,$s/_node(\(t[0-9_]*\),\(t[0-9_]*\),\(t[0-9_]*\),\(t[0-9_]*\))/_node(\1,\2,\4,\3)/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/ { /^m_usize v_v = /,$s/ = v_u;/ = v_v;/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/,/^m_opt_usize f_[0-9]*_open_body(.*) {$/ { /^m_usize v_v = /,$ { / = f_[0-9]*_node(/ { n; s/^return t[0-9_]*;/return (m_opt_usize){0};/; }; }; }'
bad_runtime headread '1{p;s/.*/#define v_next v_depth/;}'
change_runtime letread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^v_out = t[0-9_]*;/ { /^m_usize v_z = /,$s/ = 1ULL;/ = 2ULL;/; }' JzCode
change_runtime letread '/^m_opt_usize f_[0-9]*_open_body(.*) {$/,/^m_usize f_[0-9]*_spine(.*) {$/ { /^m_record_[0-9]* prior_v_a = /,/>(m_int)/s/ = 3ULL;/ = 2ULL;/; }' JzCode
change_runtime letread '/^m_opt_usize f_[0-9]*_open_body(.*) {$/,/^m_usize f_[0-9]*_spine(.*) {$/s/ = 1ULL;/ = 2ULL;/' JzCode
change_runtime letread '/^m_opt_usize f_[0-9]*_open_body(.*) {$/,/^m_usize f_[0-9]*_spine(.*) {$/ { />(m_int)/,$s/ = 3ULL;/ = 4ULL;/; }' JzCode
change_runtime letread '/^m_opt_usize f_[0-9]*_open_body(.*) {$/,/^m_usize f_[0-9]*_spine(.*) {$/ { />(m_int)/,/!=(m_int)/s/ = 0ULL;/ = 1ULL;/; }' JzCode
change_runtime letread '/^m_opt_usize f_[0-9]*_open_body(.*) {$/,/^m_usize f_[0-9]*_spine(.*) {$/ { /!=(m_int)/,$s/ = 0ULL;/ = 1ULL;/; }' JzCode
change_runtime letread '/^m_opt_usize f_[0-9]*_open_body(.*) {$/,/^m_usize f_[0-9]*_spine(.*) {$/s/ = 0;/ = 1;/' JzCode
change_runtime letread '/^m_opt_usize f_[0-9]*_open_body(.*) {$/,/^m_usize f_[0-9]*_spine(.*) {$/s/ = 4096ULL;/ = 2048ULL;/' JzCode
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*);$/p'
bad_runtime headread '/^m_opt_usize f_[0-9]*_open_body(.*);$/p'
bad_runtime headread '/^m_opt_usize f_[0-9]*_replace(.*) {$/s/m_bool v_close/m_usize v_close/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_open_body(.*);$/s/v_body/v_value/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_open_body(.*) {$/,/^m_usize f_[0-9]*_spine(.*) {$/s/ = v_body;/ = v_arg;/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_open_body(.*) {$/,/^m_usize f_[0-9]*_spine(.*) {$/s/ = v_arg;/ = v_body;/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_open_body(.*) {$/,/^m_usize f_[0-9]*_spine(.*) {$/s/ = add(/ = sub(/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_open_body(.*) {$/,/^m_usize f_[0-9]*_spine(.*) {$/s/>(m_int)/>=(m_int)/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_open_body(.*) {$/,/^m_usize f_[0-9]*_spine(.*) {$/s/if (!/if (/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_open_body(.*) {$/,/^m_usize f_[0-9]*_spine(.*) {$/s/!=(m_int)/==(m_int)/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_open_body(.*) {$/,/^m_usize f_[0-9]*_spine(.*) {$/s/WORDS(v_a->field_data)/WORDS(v_a->field_buckets)/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_open_body(.*) {$/,/^m_usize f_[0-9]*_spine(.*) {$/s/(m_opt_usize ){0}/(m_opt_usize ){1,v_arg}/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_open_body(.*) {$/,/^m_usize f_[0-9]*_spine(.*) {$/s/ = 0;/ = 2;/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_open_body(.*) {$/,/^m_usize f_[0-9]*_spine(.*) {$/s/ = 4096ULL;/ = 04096ULL;/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_open_body(.*) {$/,/^m_usize f_[0-9]*_spine(.*) {$/s/ = f_[0-9]*_replace(/ = f_0_replace(/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_open_body(.*) {$/,/^m_usize f_[0-9]*_spine(.*) {$/s/_replace(\(t[0-9_]*\),\(t[0-9_]*\),\(t[0-9_]*\),/_replace(\1,\3,\2,/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_open_body(.*) {$/,/^m_usize f_[0-9]*_spine(.*) {$/ { / = f_[0-9]*_replace(/ { n; s/^return t[0-9_]*;/return (m_opt_usize){0};/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^v_out = t[0-9_]*;/s/ = v_y;/ = v_x;/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^v_out = t[0-9_]*;/s/ = f_[0-9]*_open_body(/ = f_0_open_body(/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^v_out = t[0-9_]*;/s/_open_body(\(t[0-9_]*\),\(t[0-9_]*\),\(t[0-9_]*\))/_open_body(\1,\3,\2)/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^v_out = t[0-9_]*;/ { / = f_[0-9]*_open_body(/ { n; s/if(!/if(/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^v_out = t[0-9_]*;/s/ = v_z;/ = v_t;/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^v_out = t[0-9_]*;/ { /^m_usize v_z = /,$s/ = add(/ = sub(/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^v_out = t[0-9_]*;/s/ = f_[0-9]*_head(/ = f_0_head(/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^v_out = t[0-9_]*;/ { / = f_[0-9]*_head(/ { n; s/if(!/if(/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^v_out = t[0-9_]*;/ { / = f_[0-9]*_head(/ { n; n; s/){0}/){1,v_t}/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^v_out = t[0-9_]*;/s/ = v_r;/ = v_z;/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^v_out = t[0-9_]*;/s/^v_out = t[0-9_]*;/v_out = v_y;/'
bad_runtime headread '1{p;s/.*/#define v_body v_arg/;}'
change_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^v_a->field_budget = sub(/s/4096ULL/2048ULL/' HzCode
change_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^v_a->field_budget = sub(/s/ = 3ULL;/ = 4ULL;/' HzCode
change_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^v_a->field_budget = sub(/s/ = 1ULL;/ = 0ULL;/' HzCode
change_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_opt_bool f_[0-9]*_equal(.*) {$/ { /^v_a->field_budget = sub(/,/!=(m_int)/s/ = 5ULL;/ = 6ULL;/; }' HzCode
change_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_opt_bool f_[0-9]*_equal(.*) {$/ { /^v_a->field_budget = sub(/,$ { /!=(m_int)/,/){1,/s/ = 5ULL;/ = 6ULL;/; }; }' HzCode
change_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_opt_bool f_[0-9]*_equal(.*) {$/ { / = v_k;/,/ = 11ULL;/s/ = 11ULL;/ = 9ULL;/; }' HzCode
change_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_opt_bool f_[0-9]*_equal(.*) {$/s/ = 10ULL;/ = 8ULL;/' HzCode
change_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_opt_bool f_[0-9]*_equal(.*) {$/ { /m_usize v_out =/,$s/ = 5ULL;/ = 6ULL;/; }' HzCode
change_runtime headread '/^m_opt_usize f_[0-9]*_sort_of(.*) {$/,/^m_opt_usize f_[0-9]*_synth(.*) {$/s/ = 0ULL;/ = 1ULL;/' HzCode
change_runtime headread '/^m_opt_usize f_[0-9]*_sort_of(.*) {$/,/^m_opt_usize f_[0-9]*_synth(.*) {$/s/ = 1ULL;/ = 2ULL;/' HzCode
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^v_a->field_budget = sub(/s/>(m_int)/>=(m_int)/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^v_a->field_budget = sub(/s/ = 3ULL;/ = 03ULL;/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^v_a->field_budget = sub(/s/4096ULL/4095ULL/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^v_a->field_budget = sub(/s/==(m_int)/!=(m_int)/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^v_a->field_budget = sub(/s/ = sub(/ = add(/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_opt_bool f_[0-9]*_equal(.*) {$/ { /^v_a->field_budget = sub(/,/!=(m_int)/s/!=(m_int)/==(m_int)/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_opt_bool f_[0-9]*_equal(.*) {$/ { /^v_a->field_budget = sub(/,$ { /!=(m_int)/,/){1,/s/){1,t[0-9_]*};/){1,v_t};/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_opt_bool f_[0-9]*_equal(.*) {$/s/ = f_[0-9]*_second(/ = f_0_second(/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_opt_bool f_[0-9]*_equal(.*) {$/s/ = f_[0-9]*_first(/ = f_1000_second(/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_opt_bool f_[0-9]*_equal(.*) {$/s/m_usize v_out = t[0-9_]*;/m_usize v_out = v_x;/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_opt_bool f_[0-9]*_equal(.*) {$/ { / = 11ULL;/ { n; s/==(m_int)/!=(m_int)/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_opt_bool f_[0-9]*_equal(.*) {$/ { / = 10ULL;/ { n; s/==(m_int)/!=(m_int)/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_opt_bool f_[0-9]*_equal(.*) {$/ { / = 11ULL;/ { n; n; n; s/^/goto done; /; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_opt_bool f_[0-9]*_equal(.*) {$/ { / = 11ULL;/ { n; n; n; s/^/#define changed 1 \/\/ /; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_opt_bool f_[0-9]*_equal(.*) {$/ { /m_usize v_out =/,$s/^m_usize \(t[0-9_]*\) = v_t;/v_out = v_y; m_usize \1 = v_t;/; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_opt_bool f_[0-9]*_equal(.*) {$/s/^check(\(t[0-9_]*\)</check(\1<=/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_opt_bool f_[0-9]*_equal(.*) {$/ { / = v_out;/ { n; /^check(/d; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_opt_bool f_[0-9]*_equal(.*) {$/ { / = v_out;/ { n; s/check(\(t[0-9_]*\)</check(\1<=/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_opt_bool f_[0-9]*_equal(.*) {$/s/^v_a->field_data.data\[t[0-9_]*\]/v_a->field_data.data[v_t]/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_opt_bool f_[0-9]*_equal(.*) {$/s/^v_a->field_data.data\[\(t[0-9_]*\)\] = t[0-9_]*;/v_a->field_data.data[\1] = v_y;/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*) {$/,/^m_opt_bool f_[0-9]*_equal(.*) {$/ { /^v_a->field_data.data\[/ { n; s/ = v_out;/ = v_t;/; }; }'
bad_runtime headread '/^m_opt_usize f_[0-9]*_sort_of(.*) {$/,/^m_opt_usize f_[0-9]*_synth(.*) {$/s/ = f_[0-9]*_head(/ = f_0_head(/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_sort_of(.*) {$/,/^m_opt_usize f_[0-9]*_synth(.*) {$/s/ = f_[0-9]*_tag(/ = f_0_tag(/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_sort_of(.*) {$/,/^m_opt_usize f_[0-9]*_synth(.*) {$/s/ = f_[0-9]*_first(/ = f_0_first(/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_sort_of(.*) {$/,/^m_opt_usize f_[0-9]*_synth(.*) {$/s/ = v_u;/ = v_ty;/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_sort_of(.*) {$/,/^m_opt_usize f_[0-9]*_synth(.*) {$/s/!=(m_int)/==(m_int)/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_sort_of(.*) {$/,/^m_opt_usize f_[0-9]*_synth(.*) {$/s/if(!/if(/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_sort_of(.*) {$/,/^m_opt_usize f_[0-9]*_synth(.*) {$/s/){1,t[0-9_]*};/){1,v_ty};/'
bad_runtime headread '/^m_opt_usize f_[0-9]*_head(.*);$/p'
bad_runtime headread '/^m_opt_usize f_[0-9]*_sort_of(.*);$/p'
bad_runtime headread '/^m_opt_unit f_[0-9]*_telescope(.*) {$/,/^m_opt_unit f_[0-9]*_primitives(.*) {$/s/f_[0-9]*_sort_of(/f_0_sort_of(/'
bad_runtime headread '/^#define WORDS(s)/s/.len/.cap/'
bad_runtime headread '1{p;s/.*/#define v_out v_t/;}'
bad_runtime headread '/^static m_u64 add(/s/a<=max-b/a<=max/'
bad_runtime headread '/^static m_u64 word(/s/check(i<s.len)/check(i<=s.len)/'
change_runtime bucketread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_usize v_p = /s/ = v_k;/ = v_x;/' ZcCode
change_runtime bucketread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_usize v_p = /s/ = v_x;/ = v_y;/' ZcCode
change_runtime bucketread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_usize v_p = /s/ = v_y;/ = v_k;/' ZcCode
bad_runtime nodestore '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_usize v_p = /s/ = v_k;/ = v_x;/'
bad_runtime nodestore '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_usize v_p = /s/ = v_x;/ = v_y;/'
bad_runtime nodestore '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_usize v_p = /s/ = v_y;/ = v_k;/'
bad_runtime bucketread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_usize v_p = /s/ = v_k;/ = 0ULL;/'
bad_runtime bucketread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_usize v_p = /s/ = v_x;/ = v_loose;/'
bad_runtime bucketread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_usize v_p = /s/ = v_y;/ = v_link;/'
bad_runtime bucketread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_usize v_p = /s/ = 65537ULL;/ = 65538ULL;/'
bad_runtime bucketread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_usize v_p = /s/ = 104729ULL;/ = 104730ULL;/'
bad_runtime bucketread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_usize v_p = /s/ = 2097169ULL;/ = 2097168ULL;/'
bad_runtime bucketread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_usize v_p = /s/ = 1ULL;/ = 2ULL;/'
bad_runtime bucketread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_usize v_p = /s/= mul(/= add(/'
bad_runtime bucketread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_usize v_p = /s/= remu(/= mul(/'
bad_runtime bucketread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_usize v_p = /s/= add(\(t[0-9_]*\),\(t[0-9_]*\),/= add(\2,\1,/'
bad_runtime bucketread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_usize v_p = /s/UINT64_MAX/UINT32_MAX/'
bad_runtime bucketread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_usize v_p = /s/ = v_h;/ = v_k;/'
bad_runtime bucketread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_usize v_p = /s/WORDS(v_a->field_buckets)/WORDS(v_a->field_data)/'
bad_runtime bucketread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_opt_unit f_[0-9]*_initialize(.*) {$/ { / = f_[0-9]*_tag(/ { n; s/ = v_k;/ = v_x;/; }; }'
bad_runtime bucketread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_opt_unit f_[0-9]*_initialize(.*) {$/ { /^m_usize v_link = /,$s/ = v_x;/ = v_y;/; }'
bad_runtime bucketread '1{p;s/.*/#define v_y v_k/;}'
# Walk projects the three compared operands. Each substitution must
# reach ZgCode, while changes to the surrounding node must fail to read.
change_runtime walkread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_usize v_t = / { / = f_[0-9]*_tag(/ { n; s/ = v_k;/ = v_x;/; }; }' ZgCode
change_runtime walkread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_usize v_t = / { / = f_[0-9]*_first(/ { n; s/ = v_x;/ = v_y;/; }; }' ZgCode
change_runtime walkread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_usize v_t = / { / = f_[0-9]*_second(/ { n; s/ = v_y;/ = v_k;/; }; }' ZgCode
# Fixed metadata operations between reserve and the second bucket read.
bad_runtime walkread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_opt_unit f_[0-9]*_initialize(.*) {$/ { /^m_usize v_loose = /,/^m_usize v_link = /s/ = 2ULL;/ = 3ULL;/; }'
bad_runtime walkread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_opt_unit f_[0-9]*_initialize(.*) {$/ { /^m_usize v_loose = /,/^m_usize v_link = /s/ = 1ULL;/ = 2ULL;/; }'
bad_runtime walkread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_opt_unit f_[0-9]*_initialize(.*) {$/ { /^m_usize v_loose = /,/^m_usize v_link = /s/ = 11ULL;/ = 10ULL;/; }'
bad_runtime walkread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_opt_unit f_[0-9]*_initialize(.*) {$/ { /^m_usize v_loose = /,/^m_usize v_link = /s/if (!t/if (t/; }'
bad_runtime walkread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_opt_unit f_[0-9]*_initialize(.*) {$/ { /^m_usize v_loose = /,/^m_usize v_link = /s/ = 3ULL;/ = 4ULL;/; }'
bad_runtime walkread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_opt_unit f_[0-9]*_initialize(.*) {$/ { /^m_usize v_loose = /,/^m_usize v_link = /s/!=(m_int)/==(m_int)/; }'
bad_runtime walkread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_opt_unit f_[0-9]*_initialize(.*) {$/ { /^m_usize v_loose = /,/^m_usize v_link = /s/ = sub(/ = add(/; }'
bad_runtime walkread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_opt_unit f_[0-9]*_initialize(.*) {$/ { /^m_usize v_loose = /,/^m_usize v_link = /s/ = 4ULL;/ = 3ULL;/; }'
bad_runtime walkread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_opt_unit f_[0-9]*_initialize(.*) {$/ { /^m_usize v_loose = /,/^m_usize v_link = /s/ = v_y;/ = v_x;/; }'
bad_runtime walkread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_opt_unit f_[0-9]*_initialize(.*) {$/ { /^m_usize v_loose = /,/^m_usize v_link = /s/ = v_free;/ = v_loose;/; }'
bad_runtime walkread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_opt_unit f_[0-9]*_initialize(.*) {$/ { /^m_usize v_loose = /,/^m_usize v_link = /s/>(m_int)/>=(m_int)/; }'
bad_runtime walkread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_opt_unit f_[0-9]*_initialize(.*) {$/ { /^m_usize v_loose = /,/^m_usize v_link = /s/^v_free = /v_loose = /; }'
bad_runtime walkread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_usize v_p = /s/ = v_k;/ = v_x;/'
bad_runtime walkread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_usize v_p = /s/ = 104729ULL;/ = 104730ULL;/'
bad_runtime walkread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_usize v_p = /s/WORDS(v_a->field_buckets)/WORDS(v_a->field_data)/'
bad_runtime walkread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_usize v_t = /s/!=(m_int)/==(m_int)/'
bad_runtime walkread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_usize v_t = / { / = f_[0-9]*_first(/ { n; n; s/==(m_int)/!=(m_int)/; }; }'
bad_runtime walkread '/^m_usize f_[0-9]*_first(.*) {$/,/^}/s/ = 1ULL;/ = 2ULL;/'
bad_runtime walkread '/^m_usize f_[0-9]*_second(.*) {$/,/^}/s/ = 2ULL;/ = 1ULL;/'
bad_runtime walkread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_usize v_t = /s/ = 7ULL;/ = 6ULL;/'
bad_runtime walkread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_usize v_t = /s/WORDS(v_a->field_data)/WORDS(v_a->field_buckets)/'
bad_runtime walkread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_usize v_t = /s/){1,t[0-9_]*};/){1,v_h};/'
bad_runtime walkread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_opt_unit f_[0-9]*_initialize(.*) {$/ { /^m_usize v_link = /,$s/ = v_x;/ = v_y;/; }'
bad_runtime walkread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_opt_unit f_[0-9]*_initialize(.*) {$/ { /^m_usize v_link = /,$s/ = v_link;/ = v_k;/; }'
bad_runtime nodestore '/^m_opt_usize f_[0-9]*_node(.*);$/p'
bad_runtime nodestore '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_opt_unit f_[0-9]*_initialize(.*) {$/s/ = 7ULL;/ = 6ULL;/'
bad_runtime nodestore '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_opt_unit f_[0-9]*_initialize(.*) {$/s/ = 65537ULL;/ = 65538ULL;/'
bad_runtime nodestore '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_opt_unit f_[0-9]*_initialize(.*) {$/s/ = 160000000ULL;/ = 160000001ULL;/'
bad_runtime nodestore '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_opt_unit f_[0-9]*_initialize(.*) {$/s/ = 8ULL;/ = 9ULL;/'
bad_runtime nodestore '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_opt_unit f_[0-9]*_initialize(.*) {$/s/ = v_a->field_data.len;/ = v_a->field_data.cap;/'
bad_runtime nodestore '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_opt_unit f_[0-9]*_initialize(.*) {$/s/= sub(/= add(/'
bad_runtime nodestore '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_opt_unit f_[0-9]*_initialize(.*) {$/ { /^m_usize v_link = /,$s/ = \&v_a->field_data;/ = \&v_a->field_buckets;/; }'
bad_runtime nodestore '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_opt_unit f_[0-9]*_initialize(.*) {$/ { /^v_a->field_buckets.data\[/ { n; s/ = v_t;/ = v_h;/; }; }'
bad_runtime nodestore '/^static void f_slot_vec_push(/s/v->len++/v->len/'
bad_runtime nodestore '/^static m_bool f_slot_vec_try_reserve(/,/return 1;}/s/needed<v->cap\*2/needed<=v->cap*2/'
bad_runtime reserveread '/^static m_bool f_slot_vec_try_reserve(/,/v->cap=needed;return 1;}/s/n>limit-v->len/n>=limit-v->len/'
bad_runtime reserveread '/^static m_bool f_slot_vec_try_reserve(/,/v->cap=needed;return 1;}/s/needed=v->len+n/needed=v->cap+n/'
bad_runtime reserveread '/^static m_bool f_slot_vec_try_reserve(/,/v->cap=needed;return 1;}/s/needed<=v->cap/needed<v->cap/'
bad_runtime reserveread '/^static m_bool f_slot_vec_try_reserve(/,/v->cap=needed;return 1;}/s@v->cap<=limit/2@v->cap<limit/2@'
bad_runtime reserveread '/^static m_bool f_slot_vec_try_reserve(/,/v->cap=needed;return 1;}/s/needed<v->cap\*2/needed<=v->cap*2/'
bad_runtime reserveread '/^static m_bool f_slot_vec_try_reserve(/,/v->cap=needed;return 1;}/s/needed=v->cap\*2/needed=v->cap/'
bad_runtime reserveread '/^static m_bool f_slot_vec_try_reserve(/,/v->cap=needed;return 1;}/s/needed\*sizeof/needed+sizeof/'
bad_runtime reserveread '/^static m_bool f_slot_vec_try_reserve(/,/v->cap=needed;return 1;}/s/if(!p)/if(p)/'
bad_runtime reserveread '/^static m_bool f_slot_vec_try_reserve(/,/v->cap=needed;return 1;}/s/v->data=p;/v->data=v->data;/'
bad_runtime reserveread '/^static m_bool f_slot_vec_try_reserve(/,/v->cap=needed;return 1;}/s/v->cap=needed/v->cap=n/'
bad_runtime reserveread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_opt_unit f_[0-9]*_initialize(.*) {$/s/ = 8ULL;/ = 7ULL;/'
bad_runtime reserveread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_opt_unit f_[0-9]*_initialize(.*) {$/s/ = 160000000ULL;/ = 160000001ULL;/'
bad_runtime reserveread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_opt_unit f_[0-9]*_initialize(.*) {$/ { / = f_[0-9]*_first(/ { n; s/ = v_x;/ = v_y;/; }; }'
bad_runtime reserveread '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_opt_unit f_[0-9]*_initialize(.*) {$/ { /^m_usize v_link = /,$s/ = v_loose;/ = v_free;/; }'
bad_runtime nodestore '/^m_usize f_[0-9]*_first(.*) {$/,/^}/s/ = 1ULL;/ = 2ULL;/'
change_runtime nodestore '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_opt_unit f_[0-9]*_initialize(.*) {$/ { /^m_usize v_link = /,$s/ = v_x;/ = v_y;/; }' EzStore
change_runtime nodestore '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_opt_unit f_[0-9]*_initialize(.*) {$/ { /^m_usize v_link = /,$s/ = v_loose;/ = v_free;/; }' EzStore
change_runtime nodestore '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_opt_unit f_[0-9]*_initialize(.*) {$/ { /^m_usize v_link = /,$s/ = v_link;/ = v_k;/; }' EzStore
change_runtime nodestore '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_opt_unit f_[0-9]*_initialize(.*) {$/ { /^m_usize v_link = /,$s/ = 0ULL;/ = v_x;/; }' EzStore
change_runtime nodestore '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_opt_unit f_[0-9]*_initialize(.*) {$/ { / = f_[0-9]*_tag(/ { n; s/ = v_k;/ = v_x;/; }; }' EzGate
change_runtime nodestore '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_opt_unit f_[0-9]*_initialize(.*) {$/ { / = f_[0-9]*_first(/ { n; s/ = v_x;/ = v_y;/; }; }' EzGate
change_runtime nodestore '/^m_opt_usize f_[0-9]*_node(.*) {$/,/^m_opt_unit f_[0-9]*_initialize(.*) {$/ { / = f_[0-9]*_second(/ { n; s/ = v_y;/ = v_k;/; }; }' EzGate
change_runtime hostread '/^static m_bool f_vec_try_reserve(/,/return 1;}/s/if(needed<=v->cap)/if(needed<v->cap)/' HvReadyAfter
change_runtime hostread '/^static m_bool f_vec_try_reserve(/,/return 1;}/s/needed<v->cap\*2/needed<=v->cap*2/' HvChoice
change_runtime hostread '/^static void f_vec_push(/s/v->len<v->cap/v->len<=v->cap/' HvCanPush
change_runtime hostread '/^static void f_vec_push(/s/v->len++/++v->len/' HvStored
change_runtime hostread '/^static void f_vec_push(/s/v->len++/v->len/' HvCanPush
change_runtime hostread '/^static void f_vec_push(/s/]=x;/]=0;/' HvStored
change_runtime hostread '/^static int input(/s/!ferror/ferror/' HiError
change_runtime hostread '/^static m_opt_u8 f_read_byte(/s/c!=EOF/c==EOF/' HiByte
change_runtime hostread '/^static m_opt_u8 f_read_byte(/s/(m_u8)c/0/' HiByte
change_runtime hostread '/^static m_i64 f_os_arg(/,/^}/s/i>=/i>/' HaCases
change_runtime hostread '/^static m_i64 f_os_arg(/,/^}/s/n>out.len/n>=out.len/' HaCases
change_runtime hostread '/^static m_i64 f_os_arg(/,/^}/s/m_argv\[i\],n);/m_argv[i],0);/' HaCases
change_runtime hostread '/^static m_slice view(/s/{v.data,v.len}/{v.data,0}/' HiBreak
change_runtime mainread '/^m_u8 f_main(void) {/,/ = f_os_arg(/s/ = 1ULL;/ = 2ULL;/' HkProject
change_runtime mainread '/^m_u8 f_main(void) {/,$s/^m_usize \(t[0-9_]*\) = 2ULL;/m_usize \1 = 1ULL;/' HkSecond
change_runtime mainread '/^m_u8 f_main(void) {/,/ = f_os_arg(/s/8\([]}]\)/7\1/g' HaCases
change_runtime mainread '/^m_u8 f_main(void) {/,$s/LIT("cert")/LIT("cere")/' HkDispatch
change_runtime mainread '/^m_u8 f_main(void) {/,$s/33554432ULL/33554433ULL/' HkProject
change_runtime mainread '/^m_u8 f_main(void) {/,$s/>=(m_int)/>(m_int)/' HiContinue
change_runtime mainread '/^m_u8 f_main(void) {/,$s/ = v_c;/ = 0ULL;/' HiByte
change_runtime mainread '/^m_u8 f_main(void) {/,$s/^\(m_u8 .* = f_[0-9]*_run([^,]*,\)\(t[0-9_]*\));/m_bool t0_0 = !\2; \1t0_0);/' HkSecond
bad_runtime hostread '/^static m_bool f_vec_try_reserve(/,/return 1;}/s/realloc(v->data,needed)/realloc(v->data,n)/'
bad_runtime hostread '/^static void f_vec_push(/d'
bad_runtime hostread '/^static int input(/p'
bad_runtime hostread '/^static int input(/s/^/\/\//'
bad_runtime hostread '/^static int input(/s/^/#ifdef MAKOTO_TEST /'
bad_runtime hostread '/^static m_opt_u8 f_read_byte(/s/input()/getchar()/'
bad_runtime hostread '/^static m_i64 f_os_arg(/,/^}/s/memcpy(out.data,m_argv\[i\],n)/memcpy(m_argv[i],out.data,n)/'
bad_runtime hostread '/^static void check(/s/exit(101)/exit(0)/'
bad_runtime hostread '/^static m_slice view(/s/!v.len/!v.cap/'
bad_runtime hostread '/^#define f_main /s/mk_main/fake_main/'
bad_runtime hostread '/^#undef f_main$/d'
bad_runtime mainread '/^m_u8 f_main(void) {/,$s/ = 1ULL;/ = 0ULL;/'
bad_runtime mainread '/^m_u8 f_main(void) {/,$s/\.some)/.value)/'
bad_runtime mainread '/^m_u8 f_main(void) {/,$s/f_vec_push(/f_vec_pop(/'
bad_runtime mainread '/^m_u8 f_main(void) {/,$s/ = v_cert;/ = v_unknown;/'
bad_runtime mainread '/^m_u8 f_main(void) {/,$s/f_[0-9]*_run(/f_0_run(/'
bad_runtime mainread '/^m_u8 f_main(void) {/,$s/return t[0-9_]*;/return 0;/'
bad_runtime mainread 's/^code = f_main();/code = 0;/'
bad_runtime mainread '/^m_u8 f_main(void) {/p'
bad_runtime mainread '/^m_u8 f_main(void) {/,$s/free(v_buf.data);/;/'
mutate host-reserve-space '/^(thm HnReserve$/,/^  (fn inj /s/(BiLt n max)/(BiLe n max)/' HnReserve
mutate host-push-byte '/^(thm HnAppend$/,/^  (fn inj /s/(HvPush n (B n) K)/(HvPush n (B cap) K)/' HnAppend
mutate host-loop-length '/^(thm HnRead$/,/^  (fn inj /s/code BiZ s BiZ BiZ/code BiZ s len BiZ/' HnRead
mutate host-reach-plain '/^(thm HnPlain$/,/^  (fn inj /s/(run False s len)/(run MdTrue s len)/' HnPlain
mutate host-reach-cert '/^(thm HnCert$/,/^  (fn inj /s/(HkMain Pk2 Pk4/(HkMain Pk1 Pk4/' HnCert
bad_runtime mainread 's/^static int m_argc;/static m_u8 m_argc;/'
bad_runtime mainread '/^m_u8 f_main(void) {/s/^/_Pragma("weak f_main") /'
bad_runtime mainread 's/^#define WORDS(s) .*/#define WORDS(s) f_main/'
bad_runtime mainread 's/^#define WORDS(s) .*/#define WORDS(s) _Pragma("weak f_main")/'
bad_runtime mainread 's/zrestore(NULL);/exit(0);/'
bad_runtime mainread '/^while(zhead!=mark)/s/free(p);/exit(0);/'
# Recheck the whole run body, including the paths that report errors.
change_runtime runread '/^m_u8 f_[0-9]*_run(.*) {$/,/^m_u8 f_main(void) {$/s/>(m_int)/>=(m_int)/' DdEarly
change_runtime runread '/^m_u8 f_[0-9]*_run(.*) {$/,/^m_u8 f_main(void) {$/s/^\(m_u8 t[0-9_]* = \)1ULL;/\10ULL;/' DdStatus
change_runtime runread '/^m_u8 f_[0-9]*_run(.*) {$/,/^m_usize v_markers =/s/3ULL;/2ULL;/' DsFillStep
change_runtime runread '/^m_usize v_markers =/,/^v_markers = add(/s/^\(m_u8 t[0-9_]* = \)0ULL;/\11ULL;/' DsWalk
change_runtime runread '/^m_usize v_segment =/,/^v_segment = add(/s/1ULL;/2ULL;/' DdCertBody
change_runtime runread '/^m_usize v_segment =/,/^v_segment = add(/s/==(m_int)/!=(m_int)/' DgHeader
change_runtime runread '/^m_slice .*checked conclusions/,/^m_u8 f_main(void) {$/s/0ULL;/2ULL;/' DdStatus
change_runtime skipread '/^void f_[0-9]*_skip(.*) {$/,/ = 59ULL;/s/<(m_int)/<=(m_int)/' DgProject
change_runtime skipread '/^void f_[0-9]*_skip(.*) {$/,/^v_p->field_cursor = add(/s/ = 59ULL;/ = 58ULL;/' DgProject
change_runtime skipread '/^void f_[0-9]*_skip(.*) {$/,/^m_bool f_[0-9]*_accept(.*) {$/ { / = 59ULL;/,/ = 32ULL;/s/<(m_int)/<=(m_int)/; }' DgLine
change_runtime skipread '/^void f_[0-9]*_skip(.*) {$/,/^v_p->field_cursor = add(/s/ = 10ULL;/ = 11ULL;/' DgLine
change_runtime skipread '/^void f_[0-9]*_skip(.*) {$/,/^v_p->field_cursor = add(/s/ = 1ULL;/ = 2ULL;/' DgLine
change_runtime skipread '/^void f_[0-9]*_skip(.*) {$/,/^m_bool f_[0-9]*_accept(.*) {$/s/ = 13ULL;/ = 14ULL;/' DgProject
change_runtime skipread '/^void f_[0-9]*_skip(.*) {$/,/^m_bool f_[0-9]*_accept(.*) {$/ { / = 13ULL;/,/^v_p->field_cursor = add(/s/ = 1ULL;/ = 0ULL;/; }' DgProject
mutate driver-write-slot '/^(def DsWrite /,/^(def DsFill /s/(Q Pk1 x p z)/(Q Pk1 p y z)/' DsWrite0
mutate driver-advance '/^(def DdAdvance /,/^(def DdFour /s/(R (DrResume j)/(R j/' DdPlainBody
mutate driver-old-count '/^(def DdAsk /,/^(def DdAdvance /s/DrRoute mode seg i (BiS i)/DrRoute mode seg i i/' DdPlainBody
mutate driver-request-base '/^(def DdQuery /,/^(def DdAsk /s/(Q base)/(Q S)/' DdPlainBody
mutate driver-skip-end '/^(thm DgStop$/,/^  (fn s /s/(BiEq j z)/(BiEq j j)/' DgStop
mutate driver-skip-open '/^(thm DgOpen$/,/^  (fn s /s/(BlAccept s z j t k)/(BlAccept s z i t k)/' DgOpen
mutate driver-eof '/^(def DgFinish /,/^(def DgScan /s/(Not (BiLt i len))/(Not (BiLt len i))/' DgExact
mutate driver-dispatch '/^(thm DxProject$/,$s/(DxMap a b input len/(DxMap b a input len/' DxProject
mutate driver-output '/^(thm DxSound$/,/^  (fn th /s/(HkArgs argc n arg)/(HkArgs argc k other)/' DxSound
bad_runtime runread '/^m_u8 f_[0-9]*_run(.*) {$/,/^m_u8 f_main(void) {$/s/200000000ULL/200000001ULL/'
bad_runtime runread '/^m_u8 f_[0-9]*_run(.*) {$/,/^m_u8 f_main(void) {$/s/open dependent obligation/other diagnostic/'
bad_runtime runread '/^m_u8 f_[0-9]*_run(.*) {$/,/^m_u8 f_main(void) {$/s/continue;/break;/'
bad_runtime runread '/^m_u8 f_[0-9]*_run(.*) {$/,/^m_u8 f_main(void) {$/s/^storage_[0-9]*(&v_p,0);/storage_42(\&v_p,0);/'
bad_runtime runread '/^m_u8 f_[0-9]*_run(.*) {$/,/^m_u8 f_main(void) {$/s/f_[0-9]*_initialize(/f_99_initialize(/'
bad_runtime runread '/^m_u8 f_[0-9]*_run(.*) {$/,/^m_u8 f_main(void) {$/s/^v_stops.data\[t[0-9_]*\] = /v_stops.data[0] = /'
bad_runtime runread '/^m_u8 f_[0-9]*_run(.*) {$/,/^m_u8 f_main(void) {$/s/field_proofs/field_checks/'
bad_runtime runread '/^m_u8 f_[0-9]*_run(.*) {$/,/^m_u8 f_main(void) {$/s/return t[0-9_]*;/return 0;/'
bad_runtime runread '/^m_u8 f_[0-9]*_run(.*) {$/,/^m_u8 f_main(void) {$/s/1ULL;$/0ULL;/'
bad_runtime runread '/^static m_u64 word(/s/data\[i\]/data[0]/'
bad_runtime runread '/^#define WORDS(s)/s/\.len/.data/'
bad_runtime runread '/^m_opt_unit f_[0-9]*_declaration(.*);$/d'
bad_runtime runread '/^void f_[0-9]*_skip(.*) {$/s/v_p/v_q/'
bad_runtime runread '/^m_u8 f_[0-9]*_run(.*);$/p'
bad_runtime runread '/^m_u8 f_[0-9]*_run(.*) {$/,/^m_u8 f_main(void) {$/s/^m_usize \(t[0-9_]*\) = 0ULL;/m_usize t1_2 = 0ULL;/'
bad_runtime runread '/^m_u8 f_[0-9]*_run(.*) {$/,/^m_u8 f_main(void) {$/s/\(list_t[0-9_]*\)\[i\]/list_t1_2[i]/'
bad_runtime runread '/^m_u8 f_main(void) {$/,$s/f_[0-9]*_run(/f_13_run(/'
bad_runtime runread '/^#define WORDS(s)/p'
bad_runtime runread '/^#define WORDS(s)/s/WORDS(/WORDS (/'
bad_runtime runread '/^#define WORDS(s)/{p;s/.*/#undef WORDS/;}'
bad_runtime skipread '/^void f_[0-9]*_skip(.*) {$/,/^m_bool f_[0-9]*_accept(.*) {$/s/!=(m_int)/==(m_int)/'
bad_runtime skipread '/^void f_[0-9]*_skip(.*) {$/,/^m_bool f_[0-9]*_accept(.*) {$/s/if (!/if (/'
bad_runtime skipread '/^void f_[0-9]*_skip(.*) {$/,/^m_bool f_[0-9]*_accept(.*) {$/s/ = 59ULL;/ = 256ULL;/'
bad_runtime skipread '/^void f_[0-9]*_skip(.*) {$/,/^m_bool f_[0-9]*_accept(.*) {$/s/ = 9ULL;/ = 011ULL;/'
bad_runtime skipread '/^void f_[0-9]*_skip(.*) {$/,/^m_bool f_[0-9]*_accept(.*) {$/s/ = get(v_s,t[0-9_]*);/ = get(v_s,0);/'
bad_runtime skipread '/^void f_[0-9]*_skip(.*) {$/,/^m_bool f_[0-9]*_accept(.*) {$/s/field_cursor/field_limit/'
bad_runtime skipread '/^void f_[0-9]*_skip(.*) {$/,/^m_bool f_[0-9]*_accept(.*) {$/s/^break;/continue;/'
bad_runtime skipread '/^void f_[0-9]*_skip(.*);$/p'
bad_runtime skipread '/^void f_[0-9]*_skip(.*);$/d'
bad_runtime skipread '/^void f_[0-9]*_skip(.*) {$/s/m_record_[0-9]*/m_record_0/'
bad_runtime skipread '/^m_u8 f_[0-9]*_run(.*) {$/,/^m_u8 f_main(void) {$/s/f_[0-9]*_skip(/f_99_skip(/'
bad_runtime skipread '/^static m_u8 get(/s/data\[i\]/data[0]/'
bad_runtime skipread '/^static m_u64 add(/s/return a+b/return a/'
bad_runtime skipread '/^m_usize field_cursor;$/s/field_cursor/field_line/'
bad_runtime skipread '/^void f_[0-9]*_skip(.*) {$/s/^/\/\//'
bad_runtime skipread '/^void f_[0-9]*_skip(.*) {$/,/^m_bool f_[0-9]*_accept(.*) {$/s/ = v_v;/ = v_other;/'
# Initialize reserves and zeroes the bucket and data vectors.
mutate startup-wrong-index '/^(def IaFill /,/^(def IaDone /s/(IaAt k)/(IaAt (BiS k))/' IaFilled
mutate startup-short-row '/^(def IaEight /s/(BlP8 BiZ)/Pk6/' IaNatural
mutate startup-key-field '/^(def IaKey /,/^(def IaSentinel /s/(D Pk2)/(D Pk3)/' IaDecode
mutate startup-stale-links '/^(def IaLoad /,/^(thm IaGrow$/s/(RwLinks m Rw7 t)/(RwLinks m Rw7 s)/' IaLoaded
mutate startup-wrong-arena '/^(def IaStartup /,/^(thm IaReach$/s/flag s init/flag s s/' IaReach
change_runtime initread '/^m_opt_unit f_[0-9]*_initialize(.*) {$/,/^for(m_usize v_i=/s/ = 0ULL;/ = 1ULL;/' IaBoth
change_runtime initread '/^m_opt_unit f_[0-9]*_initialize(.*) {$/,/^m_opt_usize f_[0-9]*_fresh(.*) {$/ { /field_buckets;$/,/^m_usize t[0-9_]* =/s/ = 0ULL;/ = 1ULL;/; }' IaBoth
change_runtime initread '/^m_opt_unit f_[0-9]*_initialize(.*) {$/,/^m_opt_usize f_[0-9]*_fresh(.*) {$/ { /^f_slot_vec_push(/,/^for(m_usize v_i=/s/ = 0ULL;/ = 1ULL;/; }' IaBoth
change_runtime initread '/^m_opt_unit f_[0-9]*_initialize(.*) {$/,/^m_opt_usize f_[0-9]*_fresh(.*) {$/ { /field_data;$/,/^m_usize t[0-9_]* =/s/ = 0ULL;/ = 1ULL;/; }' IaBoth
change_runtime initread '/^static void f_slot_vec_push(/s/len<v->cap/len<=v->cap/' IaSafe
change_runtime initread '/^static void f_slot_vec_push(/s/v->len++/++v->len/' IaSafe
bad_runtime initread '/^static void f_slot_vec_push(/s/]=x;/]=0;/'
bad_runtime initread '/^static void f_slot_vec_push(/s/v->len++/v->len/'
bad_runtime initread '/^static void f_slot_vec_push(/p'
bad_runtime initread '/^static m_bool f_slot_vec_try_reserve(/,/return 1;}/s/needed\*sizeof(\*p)/needed/'
bad_runtime initread '/^static m_bool f_slot_vec_try_reserve(/,/return 1;}/s/if(!p)return 0;/if(!p)return 1;/'
bad_runtime initread '/^static m_bool f_slot_vec_try_reserve(/,/return 1;}/s/needed<=v->cap/needed<v->cap/'
bad_runtime initread '/^m_opt_unit f_[0-9]*_initialize(.*) {$/,/^for(m_usize v_i=/s/2097169ULL/2097168ULL/'
bad_runtime initread '/^m_opt_unit f_[0-9]*_initialize(.*) {$/,/^for(m_usize v_i=/s/ = 8ULL;/ = 9ULL;/'
bad_runtime initread '/^m_opt_unit f_[0-9]*_initialize(.*) {$/,/^m_opt_usize f_[0-9]*_fresh(.*) {$/ { /^f_slot_vec_push(/,/^for(m_usize v_i=/s/ = 8ULL;/ = 9ULL;/; }'
bad_runtime initread '/^m_opt_unit f_[0-9]*_initialize(.*) {$/,/^m_opt_usize f_[0-9]*_fresh(.*) {$/s/field_buckets/field_data/'
bad_runtime initread '/^m_opt_unit f_[0-9]*_initialize(.*) {$/,/^m_opt_usize f_[0-9]*_fresh(.*) {$/s/\.some=1/.some=0/'
bad_runtime initread '/^m_opt_unit f_[0-9]*_initialize(.*) {$/,/^m_opt_usize f_[0-9]*_fresh(.*) {$/s/if (!/if (/'
bad_runtime initread '/^m_opt_unit f_[0-9]*_initialize(.*) {$/,/^m_opt_usize f_[0-9]*_fresh(.*) {$/s/^f_slot_vec_push(\([^,]*\),.*/f_slot_vec_push(\1,1);/'
bad_runtime initread '/^m_opt_unit f_[0-9]*_initialize(.*);$/p'
bad_runtime initread '/^m_opt_unit f_[0-9]*_initialize(.*);$/d'
bad_runtime initread '/^m_opt_unit f_[0-9]*_initialize(.*) {$/s/m_record_[0-9]*/m_record_0/'
bad_runtime initread '/^m_u8 f_[0-9]*_run(.*) {$/,/^m_u8 f_main(void) {$/s/f_[0-9]*_initialize(/f_99_initialize(/'
bad_runtime initread '/^m_u8 f_[0-9]*_run(.*) {$/,/^m_u8 f_main(void) {$/s/^\(m_slots t[0-9_]* = \){0};/\1{.cap=1};/'
bad_runtime initread '/^m_u8 f_[0-9]*_run(.*) {$/,/^m_u8 f_main(void) {$/s/field_buckets/field_data/'
bad_runtime initread '/^m_u8 f_[0-9]*_run(.*) {$/,/^m_u8 f_main(void) {$/s/ = f_\([0-9]*\)_initialize(.*);/ = f_\1_initialize(\&v_a);/'
bad_runtime initread '/^void f_[0-9]*_closed_and_open(/,$s/f_[0-9]*_initialize(/f_99_initialize(/'
bad_runtime initread '/^typedef struct { m_bool some; m_u8 value; } m_opt_unit;/s/m_u8 value/m_bool value/'
bad_runtime initread '/^typedef struct {m_usize \*data; m_usize len,cap;} m_slots;/s/len,cap/cap,len/'
bad_runtime initread '/^m_slots field_data;$/s/field_data/field_slots/'
# Only the store projection records the fresh initializer. It relies
# on driver-fill for the two zero loops and the checked push index.
change_runtime storeinit '/^m_u8 f_[0-9]*_run(.*) {$/,/ = f_[0-9]*_initialize(/ { /\.field_rules = /,/\.field_fresh = /s/ = 0ULL;/ = 1ULL;/; }' ZnCode
bad_runtime initread '/^m_u8 f_[0-9]*_run(.*) {$/,/ = f_[0-9]*_initialize(/ { /\.field_rules = /,/\.field_fresh = /s/ = 0ULL;/ = 1ULL;/; }'
bad_runtime storeinit '/^m_u8 f_[0-9]*_run(.*) {$/,/ = f_[0-9]*_initialize(/ { /\.field_rules = /,/\.field_fresh = /s/ = 0ULL;/ = 7ULL;/; }'
bad_runtime storeinit '/^m_u8 f_[0-9]*_run(.*) {$/,/ = f_[0-9]*_initialize(/s/\.field_fresh = /.field_budget = /'
bad_runtime storeinit '/^static void f_slot_vec_push(/s/len<v->cap/len<=v->cap/'
bad_runtime storeinit '/^static void f_slot_vec_push(/s/v->len++/++v->len/'
bad_runtime storeinit '/^m_opt_unit f_[0-9]*_initialize(.*) {$/,/^for(m_usize v_i=/s/ = 0ULL;/ = 1ULL;/'
bad_runtime storeinit '/^m_opt_unit f_[0-9]*_initialize(.*) {$/,/^m_opt_usize f_[0-9]*_fresh(.*) {$/ { /field_buckets;$/,/^m_usize t[0-9_]* =/s/ = 0ULL;/ = 1ULL;/; }'
bad_runtime storeinit '/^m_opt_unit f_[0-9]*_initialize(.*) {$/,/^m_opt_usize f_[0-9]*_fresh(.*) {$/ { /^f_slot_vec_push(/,/^for(m_usize v_i=/s/ = 0ULL;/ = 1ULL;/; }'
bad_runtime storeinit '/^m_opt_unit f_[0-9]*_initialize(.*) {$/,/^m_opt_usize f_[0-9]*_fresh(.*) {$/ { /field_data;$/,/^m_usize t[0-9_]* =/s/ = 0ULL;/ = 1ULL;/; }'
bad_runtime storeinit '/^m_opt_unit f_[0-9]*_initialize(.*) {$/,/^m_opt_usize f_[0-9]*_fresh(.*) {$/ { /^f_slot_vec_push(/,/^for(m_usize v_i=/s/ = 8ULL;/ = 7ULL;/; }'
# Swap the reservation order while keeping each vector's size.
bad_runtime storeinit '/^m_opt_unit f_[0-9]*_initialize(.*) {$/,/^if (t[0-9_]*).*{$/ { s/field_buckets/field_swap/; s/field_data/field_buckets/; s/field_swap/field_data/; s/2097169ULL/size_swap/; s/8ULL/2097169ULL/; s/size_swap/8ULL/; }'
change_runtime telread '/^m_opt_unit f_[0-9]*_telescope(.*) {$/,/\.field_cursor =/s/ = 0ULL;/ = 1ULL;/' IlRead
change_runtime telread '/^m_opt_unit f_[0-9]*_telescope(.*) {$/,/\.field_used =/ { /\.field_names =/,$s/ = 0ULL;/ = 1ULL;/; }' IlRead
change_runtime telread '/^m_opt_unit f_[0-9]*_telescope(.*) {$/,/\.field_globals =/ { /\.field_used =/,$s/ = 0ULL;/ = 1ULL;/; }' IlRead
change_runtime telread '/^m_opt_unit f_[0-9]*_telescope(.*) {$/,/ = f_[0-9]*_parse(/ { / = v_a;$/ { n; s/ = 0ULL;/ = 1ULL;/; }; }' IlRead
change_runtime telread '/^m_opt_unit f_[0-9]*_telescope(.*) {$/,/ = f_[0-9]*_parse(/ { / = v_a;$/ { n; n; s/ = 0ULL;/ = 1ULL;/; }; }' IlRead
change_runtime telread '/^m_opt_unit f_[0-9]*_telescope(.*) {$/,/ = v_p.field_used;/s/!=(m_int)/==(m_int)/' IlRead
change_runtime telread '/^m_opt_unit f_[0-9]*_telescope(.*) {$/,/^m_opt_unit f_[0-9]*_primitives(.*) {$/ { / = v_p.field_used;/,/ = v_ty;/s/ = 0ULL;/ = 1ULL;/; }' IlRead
change_runtime telread '/^m_opt_unit f_[0-9]*_telescope(.*) {$/,/ = f_[0-9]*_synth(/ { / = v_ty;/,$s/ = 0ULL;/ = 1ULL;/; }' IlRegistered
change_runtime telread '/^m_opt_unit f_[0-9]*_telescope(.*) {$/,/^m_opt_unit f_[0-9]*_primitives(.*) {$/s/ = 1ULL;/ = 0ULL;/' IlRegistered
change_runtime telread '/^m_opt_unit f_[0-9]*_telescope(.*) {$/,/^m_opt_unit f_[0-9]*_primitives(.*) {$/ { /field_rules;/,$s/ = v_ty;/ = v_inferred;/; }' IlRegistered
change_runtime telread '/^m_opt_unit f_[0-9]*_telescope(.*) {$/,/^m_opt_unit f_[0-9]*_primitives(.*) {$/ { /field_rules;/,$s/ = v_ty;/ = v_universe;/; }' IlRegistered
bad_runtime telread '/^m_opt_unit f_[0-9]*_telescope(.*) {$/,/^m_opt_unit f_[0-9]*_primitives(.*) {$/s/if(!/if(/'
bad_runtime telread '/^m_opt_unit f_[0-9]*_telescope(.*) {$/,/^m_opt_unit f_[0-9]*_primitives(.*) {$/s/ = v_inferred;/ = v_ty;/'
bad_runtime telread '/^m_opt_unit f_[0-9]*_telescope(.*) {$/,/^m_opt_unit f_[0-9]*_primitives(.*) {$/s/field_rules/field_data/'
bad_runtime telread '/^m_opt_unit f_[0-9]*_telescope(.*) {$/,/^m_opt_unit f_[0-9]*_primitives(.*) {$/s/field_cursor/field_limit/'
bad_runtime telread '/^m_opt_unit f_[0-9]*_telescope(.*) {$/,/^m_opt_unit f_[0-9]*_primitives(.*) {$/s/ = v_p.field_used;/ = v_p.field_globals;/'
bad_runtime telread '/^m_opt_unit f_[0-9]*_telescope(.*) {$/,/^m_opt_unit f_[0-9]*_primitives(.*) {$/s/\.some=1/.some=0/'
bad_runtime telread '/^m_opt_unit f_[0-9]*_telescope(.*) {$/,/^m_opt_unit f_[0-9]*_primitives(.*) {$/s/storage_[0-9]*(&v_p,0);/;/'
bad_runtime telread '/^m_opt_unit f_[0-9]*_telescope(.*) {$/,/^m_opt_unit f_[0-9]*_primitives(.*) {$/s/f_[0-9]*_parse(/f_42_parse(/'
bad_runtime telread '/^m_opt_unit f_[0-9]*_telescope(.*) {$/,/^m_opt_unit f_[0-9]*_primitives(.*) {$/s/f_[0-9]*_synth(/f_42_synth(/'
bad_runtime telread '/^m_opt_unit f_[0-9]*_telescope(.*) {$/,/^m_opt_unit f_[0-9]*_primitives(.*) {$/s/f_[0-9]*_sort_of(/f_42_sort_of(/'
bad_runtime telread '/^m_opt_unit f_[0-9]*_primitives(.*) {$/,/^m_u8 f_[0-9]*_run(.*) {$/s/f_[0-9]*_telescope(/f_42_telescope(/'
bad_runtime telread '/^m_u8 f_[0-9]*_run(.*) {$/,/^m_u8 f_main(void) {$/s/f_[0-9]*_primitives(/f_42_primitives(/'
bad_runtime telread '/^m_opt_unit f_[0-9]*_primitives(.*) {$/,/^m_u8 f_[0-9]*_run(.*) {$/s/if(!/if(/'
bad_runtime telread '/^m_opt_unit f_[0-9]*_primitives(.*) {$/,/^m_u8 f_[0-9]*_run(.*) {$/s/^return t[0-9_]*;/return (m_opt_unit){.some=1};/'
bad_runtime telread '/^m_opt_unit f_[0-9]*_primitives(.*) {$/,/^m_u8 f_[0-9]*_run(.*) {$/s/(Pi A Type B Type Type)/(Pi A Type B Type Type)\\012/'
bad_runtime telread '/^m_opt_unit f_[0-9]*_primitives(.*) {$/,/^m_u8 f_[0-9]*_run(.*) {$/s/(Pi A Type B Type Type)/(Pi A Type B Type Type)" "Z/'
bad_runtime telread '/^m_opt_unit f_[0-9]*_primitives(.*) {$/,/^m_u8 f_[0-9]*_run(.*) {$/s/^m_slice t[0-9_]* = LIT/m_slice t5_5 = LIT/'
bad_runtime telread '/^m_opt_unit f_[0-9]*_primitives(.*) {$/,/^m_u8 f_[0-9]*_run(.*) {$/ { /^(Pi/!s/return (m_opt_unit ){0}/return (m_opt_unit ){.some=1}/; }'
bad_runtime telread '/^m_opt_unit f_[0-9]*_primitives(.*);$/d'
bad_runtime telread '/^m_opt_unit f_[0-9]*_telescope(.*);$/p'
bad_runtime telread '/^m_opt_usize f_[0-9]*_parse(.*);$/s/v_mode/v_flavor/'
bad_runtime telread '/^m_opt_usize f_[0-9]*_synth(.*) {$/s/v_depth/v_rank/'
bad_runtime telread '/^m_opt_usize f_[0-9]*_sort_of(.*) {$/s/v_ty/v_term/'
bad_runtime telread '/^m_usize field_used;$/s/field_used/field_top/'
bad_runtime telread '/^#define LIT(s)/s/sizeof(s)-1/sizeof(s)/'
bad_runtime telread '/^m_opt_unit f_[0-9]*_primitives(.*) {$/,/^m_u8 f_[0-9]*_run(.*) {$/s/^\(m_opt_unit .* = f_[0-9]*_telescope(\)\(t[0-9_]*\),\(t[0-9_]*\));/\1\3,\2);/'
bad_runtime telread '/^m_opt_unit f_[0-9]*_primitives(.*) {$/,/^m_u8 f_[0-9]*_run(.*) {$/ { / = f_[0-9]*_telescope(/p; }'
bad_runtime telread '/^m_opt_unit f_[0-9]*_primitives(.*) {$/,/^m_u8 f_[0-9]*_run(.*) {$/ { / = f_[0-9]*_telescope(/d; }'
bad_runtime telread '/^m_opt_unit f_[0-9]*_telescope(.*) {$/,/^m_opt_unit f_[0-9]*_primitives(.*) {$/s/^\(m_opt_usize .* = f_[0-9]*_parse(.*,\)\(t[0-9_]*\),\(t[0-9_]*\));/\1\3,\2);/'
bad_runtime telread '/^m_opt_unit f_[0-9]*_telescope(.*) {$/,/^m_opt_unit f_[0-9]*_primitives(.*) {$/s/field_names = t[0-9_]*;/field_names = (m_slots){.cap=1};/'
# Reproject just the program. Keep the reference lookup parameters
# fixed, so a changed instruction must fail in the execution proof.
ops_case() {
    sed "$1" dependent.c > altered.c
    if cmp -s dependent.c altered.c; then echo "No change for $1" >&2; exit 1; fi
    rc=0
    ./primread ops < altered.c > changed || rc=$?
    if [ "$2" = reject ]; then
        test "$rc" = 1 && test ! -s changed || { echo "Expected instruction refusal for $1" >&2; exit 1; }
        count=$((count+1))
    else
        test "$rc" = 0
        replace_fragment invert-c-code "$1" "$2"
    fi
}
ops_case '/ = word(WORDS(v_a->field_rules),/,/^void f_[0-9]*_skip(.*) {$/ { / = v_out;/,$s/ = 6ULL;/ = 7ULL;/; }' CxTail
ops_case '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/ = word(WORDS(v_a->field_rules),/s/ = 13ULL;/ = 12ULL;/' CxTags
ops_case '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/ = word(WORDS(v_a->field_rules),/ { / = 13ULL;/,$s/ = 0ULL;/ = 1ULL;/; }' CxRule
ops_case '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/ = word(WORDS(v_a->field_rules),/ { / = 13ULL;/,$s/>(m_int)/>=(m_int)/; }' CxRule
ops_case '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/ = word(WORDS(v_a->field_rules),/ { / = 13ULL;/,$s/ = 1ULL;/ = 0ULL;/; }' CxRule
ops_case '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^v_a->field_budget = sub(/s/>(m_int)/>=(m_int)/' CxEnter
ops_case '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^v_a->field_budget = sub(/s/ = 3ULL;/ = 2ULL;/' CxEnter
ops_case '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^v_a->field_budget = sub(/s/ = 1ULL;/ = 0ULL;/' CxEnter
ops_case '/^static m_u64 sub(/s/a<=max/a<max/' reject
ops_case '/^static m_u64 sub(/s/b<=a/b<a/' reject
ops_case '/ = word(WORDS(v_a->field_rules),/,/^void f_[0-9]*_skip(.*) {$/ { / = v_out;/,$ { / = add(/ { n; /^check(.*<v_a->field_data.len);$/d; }; }; }' reject
ops_case '/ = word(WORDS(v_a->field_rules),/,/^void f_[0-9]*_skip(.*) {$/ { / = v_out;/ { n; /^check(.*<v_a->field_data.len);$/d; }; }' reject
ops_case '/ = word(WORDS(v_a->field_rules),/,/^void f_[0-9]*_skip(.*) {$/ { /^v_a->field_data.data\[/,$s/){1,/){0,/; }' reject
ops_case '/ = word(WORDS(v_a->field_rules),/,/^void f_[0-9]*_skip(.*) {$/ { / = v_out;/,$ { / = v_out;/ { N; /\n.* = 3ULL;/s/ = v_out;/ = v_t;/; }; }; }' reject
# The primitive arm rejoins the function at its result checks and memo store.
change_runtime primread '/ = word(WORDS(v_a->field_rules),/,/^void f_[0-9]*_skip(.*) {$/ { / = v_out;/,$s/ = 6ULL;/ = 7ULL;/; }' FvTransfer
bad_runtime primread '/ = word(WORDS(v_a->field_rules),/,/^void f_[0-9]*_skip(.*) {$/ { / = v_out;/,$s/ = 3ULL;/ = 2ULL;/; }'
bad_runtime primread '/ = word(WORDS(v_a->field_rules),/,/^void f_[0-9]*_skip(.*) {$/ { / = v_out;/,$s/==(m_int)/!=(m_int)/; }'
bad_runtime primread '/ = word(WORDS(v_a->field_rules),/,/^void f_[0-9]*_skip(.*) {$/ { / = v_out;/,$s/!=(m_int)/==(m_int)/; }'
bad_runtime primread '/ = word(WORDS(v_a->field_rules),/,/^void f_[0-9]*_skip(.*) {$/ { / = v_out;/,$s/ = v_t;/ = v_out;/; }'
bad_runtime primread '/ = word(WORDS(v_a->field_rules),/,/^void f_[0-9]*_skip(.*) {$/ { / = v_out;/,$s/ = 6ULL;/ = 06ULL;/; }'
bad_runtime primread '/ = word(WORDS(v_a->field_rules),/,/^void f_[0-9]*_skip(.*) {$/ { / = v_out;/,$s/ = add(/ = sub(/; }'
bad_runtime primread '/ = word(WORDS(v_a->field_rules),/,/^void f_[0-9]*_skip(.*) {$/ { / = v_out;/,$s/WORDS(v_a->field_data)/WORDS(v_a->field_rules)/; }'
bad_runtime primread '/ = word(WORDS(v_a->field_rules),/,/^void f_[0-9]*_skip(.*) {$/ { / = v_out;/,$s/^check(.*<v_a->field_data.len);$//; }'
bad_runtime primread '/ = word(WORDS(v_a->field_rules),/,/^void f_[0-9]*_skip(.*) {$/ { / = v_out;/,$s/field_data.data\[/field_rules.data[/; }'
bad_runtime primread '/ = word(WORDS(v_a->field_rules),/,/^void f_[0-9]*_skip(.*) {$/ { / = v_out;/,$s/field_data.data\[t[0-9_]*\]/field_data.data[v_t]/; }'
bad_runtime primread '/ = word(WORDS(v_a->field_rules),/,/^void f_[0-9]*_skip(.*) {$/ { / = v_out;/,$s/\] = t[0-9_]*;/] = v_t;/; }'
bad_runtime primread '/ = word(WORDS(v_a->field_rules),/,/^void f_[0-9]*_skip(.*) {$/ { / = v_out;/,$s/){1,t[0-9_]*};/){1,v_t};/; }'
bad_runtime primread '/ = word(WORDS(v_a->field_rules),/,/^void f_[0-9]*_skip(.*) {$/ { /^v_a->field_data.data\[/ { n; s/ = v_out;/ = v_t;/; }; }'
bad_runtime primread '/ = word(WORDS(v_a->field_rules),/,/^void f_[0-9]*_skip(.*) {$/ { / = v_out;/,$s/^m_usize \(t[0-9_]*\) = v_t;/v_out = v_y; m_usize \1 = v_t;/; }'
bad_runtime primread '/ = word(WORDS(v_a->field_rules),/ { n; n; n; s/^/WORDS(v_a->field_data); /; }'
bad_runtime primread '/ = word(WORDS(v_a->field_rules),/ { n; n; n; s/^/#define unreachable 1 \/\/ /; }'
bad_runtime primread '1{p;s/.*/#define v_abstraction v_y/;}'
bad_runtime primread '1{p;s|.*|// '"$(printf '\r')"' int extra;|;}'
change_runtime primread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/ = word(WORDS(v_a->field_rules),/s/ = 13ULL;/ = 12ULL;/' IlIndex
change_runtime primread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/ = word(WORDS(v_a->field_rules),/ { / = 13ULL;/,$s/ = 0ULL;/ = 1ULL;/; }' IlIndex
change_runtime primread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/ = word(WORDS(v_a->field_rules),/ { / = 13ULL;/,$s/>(m_int)/>=(m_int)/; }' IlIndex
change_runtime primread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/ = word(WORDS(v_a->field_rules),/ { / = 13ULL;/,$s/ = 1ULL;/ = 0ULL;/; }' IlIndex
# The successful prefix of synth includes the depth and loose-bound
# checks and the charge against the original arena budget.
change_runtime primread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^v_a->field_budget = sub(/s/>(m_int)/>=(m_int)/' FgCharged
change_runtime primread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^v_a->field_budget = sub(/s/ = 3ULL;/ = 2ULL;/' FgClosed
change_runtime primread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^v_a->field_budget = sub(/s/ = 1ULL;/ = 0ULL;/' FgCharged
bad_runtime primread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^v_a->field_budget = sub(/s/>(m_int)/<(m_int)/'
bad_runtime primread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^v_a->field_budget = sub(/s/ = 3ULL;/ = 03ULL;/'
bad_runtime primread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^v_a->field_budget = sub(/s/ = 1ULL;/ = 16ULL;/'
bad_runtime primread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^v_a->field_budget = sub(/s/==(m_int)/!=(m_int)/'
bad_runtime primread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/^v_a->field_budget = sub(/s/!=(m_int)/==(m_int)/'
bad_runtime primread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/ = word(WORDS(v_a->field_rules),/s/2048ULL/2049ULL/'
bad_runtime primread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/ = word(WORDS(v_a->field_rules),/s/ = 6ULL;/ = 7ULL;/'
# Change the test and reload independently, including the result of the early return.
bad_runtime primread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/ = word(WORDS(v_a->field_rules),/ { /^v_a->field_budget = sub(/,/!=(m_int)/s/ = 6ULL;/ = 5ULL;/; }'
bad_runtime primread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/ = word(WORDS(v_a->field_rules),/ { /^v_a->field_budget = sub(/,/!=(m_int)/s/!=(m_int)/==(m_int)/; }'
bad_runtime primread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/ = word(WORDS(v_a->field_rules),/ { /^v_a->field_budget = sub(/,$ { /!=(m_int)/,/){1,/s/ = 6ULL;/ = 7ULL;/; }; }'
bad_runtime primread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/ = word(WORDS(v_a->field_rules),/ { /^v_a->field_budget = sub(/,$ { /!=(m_int)/,/){1,/s/WORDS(v_a->field_data)/WORDS(v_a->field_rules)/; }; }'
bad_runtime primread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/ = word(WORDS(v_a->field_rules),/ { /^v_a->field_budget = sub(/,/){1,/s/){1,t[0-9_]*};/){1,v_t};/; }'
bad_runtime primread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/ = word(WORDS(v_a->field_rules),/s/^v_a->field_budget = sub(/v_a->field_budget = add(/'
bad_runtime primread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/ = word(WORDS(v_a->field_rules),/s/ = 128ULL;/ = 129ULL;/'
bad_runtime primread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/ = word(WORDS(v_a->field_rules),/s/ = 12ULL;/ = 13ULL;/'
bad_runtime primread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/ = word(WORDS(v_a->field_rules),/s/f_[0-9]*_first(/f_0_first(/'
bad_runtime primread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/ = word(WORDS(v_a->field_rules),/s/f_[0-9]*_first(/f_1000_second(/'
bad_runtime primread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/ = word(WORDS(v_a->field_rules),/s/f_[0-9]*_node(/f_0_node(/'
bad_runtime primread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/ = word(WORDS(v_a->field_rules),/s/field_rules.len/field_data.len/'
bad_runtime primread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/ = word(WORDS(v_a->field_rules),/s/WORDS(v_a->field_rules)/WORDS(v_a->field_data)/'
bad_runtime primread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/ = word(WORDS(v_a->field_rules),/ { / = 13ULL;/,$s/ = sub(/ = add(/; }'
bad_runtime primread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/ = word(WORDS(v_a->field_rules),/ { / = 13ULL;/,$s/ = v_x;/ = v_y;/; }'
bad_runtime primread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/ = word(WORDS(v_a->field_rules),/ { / = 13ULL;/,$s/if (!/if (/; }'
bad_runtime primread '/^m_opt_usize f_[0-9]*_synth(.*) {$/,/ = word(WORDS(v_a->field_rules),/ { / = 13ULL;/,$s/(m_opt_usize ){0}/(m_opt_usize ){1,0}/; }'
bad_runtime primread '/ = word(WORDS(v_a->field_rules),/ { n; s/^v_out = t[0-9_]*;/v_out = v_y;/; }'
bad_runtime primread '/^m_usize f_[0-9]*_tag(.*) {$/,/^}/s/field_data/field_rules/'
bad_runtime primread '/^m_usize f_[0-9]*_first(.*) {$/,/^}/s/ = 1ULL;/ = 2ULL;/'
bad_runtime primread '/^m_usize f_[0-9]*_second(.*) {$/,/^}/s/ = 2ULL;/ = 1ULL;/'
bad_runtime primread '/^m_opt_usize f_[0-9]*_synth(.*) {$/s/^/\/\//'
bad_runtime primread '/^m_opt_usize f_[0-9]*_synth(.*);$/p'
bad_runtime primread '/^static m_u64 add(/s/b<=max/b<max/'
bad_runtime primread '/^static m_u64 add(/s/a<=max-b/a<=max/'
bad_runtime primread '/^static m_u64 add(/s/return a+b/return a-b/'
bad_runtime primread '/^static m_u64 word(/s/check(i<s.len)/check(i<=s.len)/'
bad_runtime primread '/^static m_u64 sub(/s/return a-b/return b-a/'
bad_runtime primread '/^static m_u64 word(/s/data\[i\]/data[0]/'
bad_runtime primread '/^#define WORDS(s)/s/.len/.cap/'
bad_runtime primread '/^m_opt_unit f_[0-9]*_telescope(.*) {$/,/^m_opt_unit f_[0-9]*_primitives(.*) {$/s/f_[0-9]*_synth(/f_0_synth(/'
# A well-formed changed literal still projects. It must disagree with
# the independently extracted source rows at exactly this position.
sed '/^m_opt_unit f_[0-9]*_primitives(.*) {$/,/^m_u8 f_[0-9]*_run(.*) {$/s/(Pi A Type B Type Type)/(Pi A Type B Type Prop)/' dependent.c > altered.c
./telread rows < altered.c > changed
if cmp -s changed source.rows; then echo 'Changed primitive escaped comparison' >&2; exit 1; fi
sed '7s/B Type Type/B Type Prop/' source.rows > expected.rows
cmp expected.rows changed
count=$((count+1))
# The unused binder can be renamed without changing the de Bruijn tree.
# The independent rendering must still detect the changed spelling.
sed 's/(Pi A Type B Type Type)/(Pi A Type C Type Type)/' "$src/../kernel.mkt" > altered.mkt
./telescopes syntax < altered.mkt > same-tree
cmp same-tree telescopes-kt.def
./telescopes text < altered.mkt > changed
replace_fragment loader-batch renamed-binder IbInspect
change_source() {
    sed "$2" "$src/../$1.mkt" > altered.mkt
    ./reflect < altered.mkt > reflected
    if [ "$1" = kernel ]; then cat reflected archive-check > changed
    else cat small-check reflected > changed; fi
    replace_fragment guards "$2" "${3:-Ms(Small|Archive)Refines}"
}
change_source kernel 's/equal(\&mut a,ty,actual,0)/equal(\&mut a,ty,ty,0)/'
change_source terms 's/actual,ty,depth+1/actual,actual,depth+1/'
change_source kernel '/^fn check(/,/^}/s/if !ok {/if ok {/'
change_source terms '/^fn check(/,/^}/s/if !ok {/if ok {/'
change_source kernel 's/equal(\&mut a,domain,arg,0)/equal(\&mut a,domain,domain,0)/' MfSmallApply
change_source kernel 's/open_body(\&mut a,body,y)/open_body(\&mut a,body,x)/' MfSmallApply
change_source kernel 's/open_body(\&mut a,y,x)/open_body(\&mut a,x,y)/' MfSmallLocal
change_source terms 's/u.y,p.x,depth+1/u.y,p.y,depth+1/' MfArchiveApply
change_source terms 's/open_term(\&mut w,p.y,u.y)/open_term(\&mut w,p.y,u.x)/' MfArchiveApply
change_source terms 's/open_term(\&mut w,u.z,u.y)/open_term(\&mut w,u.y,u.z)/' MfArchiveLocal
change_source kernel 's/u > v { u } else { v }/u > v { v } else { u }/' MlSmallProduct
change_source terms 's/imax(\&mut l,dom,cod)/imax(\&mut l,cod,dom)/' MlArchiveProduct
change_source kernel 's/PI,x,abstraction/PI,y,abstraction/' MlLambda
change_source terms 's/PI,u.x,closed,0/PI,u.y,closed,0/' MlArchiveLambda
change_head() {
    sed "$2" "$src/../$1.mkt" > altered.mkt
    if [ "$1" = kernel ]; then
        ./reflect head < altered.mkt > changed
        ./reflect head < "$src/../terms.mkt" >> changed
    else
        ./reflect head < "$src/../kernel.mkt" > changed
        ./reflect head < altered.mkt >> changed
    fi
    replace_fragment head "$2" "$3"
}
change_head kernel 's/open_body(\&mut a,body,y)/open_body(\&mut a,body,x)/' MhSmallStep
change_head kernel 's/open_body(\&mut a,y,x)/open_body(\&mut a,x,y)/' MhSmallZeta
change_head terms 's/open_term(\&mut w,body,u.y)/open_term(\&mut w,body,u.x)/' MhArchiveStep
change_head terms 's/open_term(\&mut w,u.z,u.y)/open_term(\&mut w,u.y,u.z)/' MhArchiveZeta
change_head kernel 's/let body = second(\&a,f);/let body = first(\&a,f);/' MhSmallStep
change_head terms 's/let body = second(\&w,f);/let body = first(\&w,f);/' MhArchiveStep
sed 's/next == rebuilt/next != rebuilt/' "$src/../terms.mkt" > altered.mkt
rc=0
./reflect head < altered.mkt > changed || rc=$?
test "$rc" = 1
test ! -s changed
count=$((count+1))
change_type() {
    source_file=kernel
    reader_arg=
    case "$2" in
        Ts*) fragment=telescopes ;;
        Rc*) fragment=recursor ;;
        Rd*) fragment=reductions ;;
        Ev*) fragment=evaluate source_file=terms ;;
        Mg*) fragment=flags source_file=terms reader_arg=cache ;;
        Md*|Mt*) fragment=names reader_arg=names ;;
        Mj*) fragment=joint source_file=joint ;;
        *) exit 2 ;;
    esac
    sed "$1" "$src/../$source_file.mkt" > altered.mkt
    if [ -n "$reader_arg" ]; then ./reflect "$reader_arg" < altered.mkt > changed
    elif [ "$fragment" = joint ]; then ./jointread < altered.mkt > changed
    else "./$fragment" < altered.mkt > changed; fi
    replace_fragment "$fragment" "$1" "$2"
}
change_type 's/return Some(state == 1)/return Some(state == 2)/' MgRefine
change_type 's/EQUIV,x,y,0/EQUIV,x,x,0/' MgRefine
change_type 's/data\[key+6\] = 3/data[key+6] = 1/' MgWrites
change_type 's/if ok { 1usize } else { 2usize }/if ok { 1usize } else { 1usize }/' MgWrites
change_type 's/if theorem { 1usize } else { 0usize }/if theorem { 1usize } else { 1usize }/' MdSource
change_type '/if p.names\[4\*id+3\] != 1/d' MdSource
change_type 's/check(\&mut a,value,ty)/check(\&mut a,ty,ty)/' MdBody
change_type 's/segment == 2/segment == 1/' MtEarly
change_type 's/p.checks > checks/p.checks == checks/' MtEarly
change_type 's/ || (cert \&\& p.checks == 0)//' MtNonempty
change_type 's/ty,value,sealed || check/value,ty,sealed || check/' MjExact
change_type 's/\.tag != 5/.tag != 3/' MjBefore
change_type 's/APP,step,point/APP,step,evidence/' RdPairDispatch
change_type 's/APP,f,pred/APP,f,v/' RdRecDispatch
change_type 's/LIT,v+1,0/LIT,v+0,0/' RdSucc
change_type 's/(-> (Prod A B) A)/(-> (Prod A B) B)/' TsBinary
change_type 's/(-> (Q x) (Q y))/(-> (Q x) (Q x))/' TsIrrel
change_type 's/(Q (pack A P x h))/(Q x)/' TsFirstCase
change_type 's/APP,p3,p0/APP,p2,p0/' RcExact
change_type 's/APP,succ,p1/APP,succ,p0/' RcExact
change_type 's/SORT,u,0/SORT,0,0/' RcExact
change_type 's/PI,motive,on_z/PI,naturals,on_z/' RcExact
change_type 's/r = m+n;/r = m*n;/' EvAddSound
change_type 's/r = m\*n;/r = m+n;/' EvMulSound
change_type 's/r \*= m;/r += m;/' EvPowerLoop
change_type 's/m > MAX_NUM-n/m > MAX_NUM-m/' EvAddSound
change_type 's/if m > n { r = m-n;/if m > n { r = n-m;/' EvSubValue
change_type 's/k == 3 \&\& m < n/k == 4 \&\& m < n/' EvDispatch
change_type 's/let n = first(\&w,b);/let n = first(\&w,a);/' EvCallSound
change_row() {
    sed "$2" "$src/../$1.mkt" > altered.mkt
    if [ "$1" = kernel ]; then
        ./rows < altered.mkt > changed
        ./rows < "$src/../terms.mkt" >> changed
    else
        ./rows < "$src/../kernel.mkt" > changed
        ./rows < altered.mkt >> changed
    fi
    replace_fragment rows "$2" "$3"
}
change_row kernel 's/second(\&a,p) == y/second(\&a,p) == x/' RwSmallKey
change_row kernel 's/vec_push(\&mut a.data,link);/vec_push(\&mut a.data,0);/' RwCompactStore
change_row terms 's/ \&\& t.z == z//' RwArchiveKey
change_row terms 's/w.data\[i+6\] = 0;/w.data[i+6] = 3;/' RwArchiveStore
# Use both real sources for each combined projection. The lexical
# actions are checked for agreement above and replaced as one unit.
change_reader() {
    reader=$1 part=$2 source_file=$3
    sed "$4" "$src/../$source_file.mkt" > altered.mkt
    case "$part/$source_file" in
        framing/kernel|spelling/kernel|scope/kernel|atoms/kernel|construct/kernel|numerals/kernel|name-ops/kernel|name-seek/kernel)
            "./$reader" < altered.mkt > changed
            "./$reader" < "$src/../joint.mkt" >> changed ;;
        framing/joint|spelling/joint|scope/joint|atoms/joint|construct/joint|numerals/joint|name-ops/joint|name-seek/joint)
            "./$reader" < "$src/../kernel.mkt" > changed
            "./$reader" < altered.mkt >> changed ;;
        parse/joint) ./parseread joint < altered.mkt > changed ;;
        imports/joint)
            ./pathread < altered.mkt > changed
            ./pathread < "$src/../graph.mkt" >> changed ;;
        imports/graph)
            ./pathread < "$src/../joint.mkt" > changed
            ./pathread < altered.mkt >> changed ;;
        *) "./$reader" < altered.mkt > changed ;;
    esac
    replace_fragment "$part" "$4" "$5"
}
change_reader stateread parser-state kernel 's/add_name(\&mut p,start,end,0/add_name(\&mut p,end,end,0/' PtBinder
change_reader stateread parser-state joint 's/add_name(\&mut p,start,end,0/add_name(\&mut p,start,start,0/' PtBinder
change_reader stateread parser-state kernel 's/add_name(\&mut p,0,0,0/add_name(\&mut p,1,0,0/' PtArrow
change_reader stateread parser-state joint 's/add_name(\&mut p,0,0,0/add_name(\&mut p,0,1,0/' PtArrow
change_reader stateread parser-state kernel 's/p.used += 1;/p.used += 0;/' PtArrow
change_reader stateread parser-state joint '/let body = parse/,/return node(.*mode,ty,body)/s/p.used -= 1;/p.used -= 0;/' PtBinder
change_reader stateread parser-state kernel '/let codomain = parse/,/return node(.*PI,domain,codomain)/s/p.used -= 1;/p.used -= 0;/' PtArrow
change_reader stateread parser-state joint '/parse(.*depth+1/s/depth+1/depth+0/' PtArgument
change_reader stateread parser-state kernel 's/p.cursor = saved;/p.cursor = p.cursor;/' PtRestore
change_reader declread prefix kernel 's/value = opaque;/value = value;/' PyTheoremStep
change_reader declread prefix kernel 's/start,end,value/end,start,value/' PySave
change_reader declread prefix kernel '/^fn add_name(/,/^}/s/p.used += 1;/p.used += 0;/' PySave
change_reader declread prefix kernel '/let body = parse/s/a,0,0)/a,0,1)/' PyRead
change_reader declread prefix kernel '/let ty = parse/s/a,0,0)/a,1,0)/' PyRead
change_reader declread prefix kernel '/let sealed = same/s/b"thm"/b"def"/' PyTheoremStep
change_reader declread prefix kernel '/!check .* !sealed/s/b"def"/b"thm"/' PyDefineStep
change_reader jdeclread joint-prefix joint '/graph::define/s/start\.\.end/start..start/' JpAdd
change_reader jdeclread joint-prefix joint 's/start,end,index/start,end,value/' JpAdd
change_reader jdeclread joint-prefix joint '/let v = parse/s/g,0,0)/g,1,0)/' JpFrames
change_reader jdeclread joint-prefix joint '/^fn add_name(/,/^}/s/p.used += 1;/p.used += 0;/' JpAdd
change_reader jdeclread joint-prefix joint '/let id = lookup/s/start\.\.end/end..end/' JpFresh
change_reader moderead modes kernel 's/if !cert || markers/if cert || markers/' PyOnly
change_reader moderead modes kernel 's/if cert \&\& markers/if !cert \&\& markers/' PyFrameCert
change_reader moderead modes kernel 's/segment == 2/segment == 1/' PyRoutePlain
change_reader moderead modes kernel 's/p.checks > checks/p.checks == checks/' PyRoutePlain
change_reader moderead modes kernel 's/if p.proofs == 0/if p.checks == 0/' PyExitPlain
change_reader moderead modes kernel 's/cert \&\& p.checks == 0/cert \&\& p.proofs == 0/' PyExitPlain
change_reader moderead modes kernel '/^fn run(/,/^}/s/globals: 0/globals: 1/' PyBegin
change_reader moderead modes kernel '/^fn run(/,/^}/s/p.cursor += 1/p.cursor += 0/' PyContinue
change_reader moderead modes kernel 's/segment += 1/segment += 0/' PyContinue
change_reader moderead modes kernel 's/if segment == markers/if segment != markers/' PyStopPlain
change_reader storeread graph-store graph 's/g.names.len()\/6/g.names.len()\/7/' JfWidths
change_reader storeread graph-store graph 's/let i = id\*25;/let i = id*24;/' JfWidths
change_reader storeread graph-store graph 's/,d.ty);/,d.value);/' JwDeclWritten
change_reader storeread graph-store graph 's/,n.decl);/,n.link);/' JwNameWritten
change_reader storeread graph-store graph '/^pub fn define(/,/^}/s/Some(id)/Some(decls(\&g))/' JwReturned
change_reader storeread graph-store graph 's/decl: g.names\[i+3\]/decl: g.names[i+2]/' JwKeepLink
change_reader storeread graph-store graph 's/tag: g.decls\[i\]/tag: g.decls[i+1]/' JwKeepTag
change_reader storeread graph-store graph 's/name: g.decls\[i+1\]/name: g.decls[i]/' JwKeepName
change_reader storeread graph-store graph 's/ty: g.decls\[i+4\]/ty: g.decls[i+5]/' JwKeepTy
change_reader storeread graph-store graph 's/value: g.decls\[i+5\]/value: g.decls[i+4]/' JwKeepVal
change_reader limitread graph-bounds graph 's/if id > 2000000/if id > 2000001/' JwNameFit
change_reader limitread graph-bounds graph 's/if decls(\&g) >= 2000001/if decls(\&g) > 2000001/' JwDeclFit
change_reader limitread graph-bounds graph 's/200000/300000/g' JwLimit
change_reader entryread entry kernel 's/b"cert"/b"cere"/' EcOptions
change_reader entryread entry kernel 's/len == 4/len == 3/' EcOptions
change_reader entryread entry kernel 's/len != -2/len != 0/' EcOptions
change_reader entryread entry kernel 's/os_arg(2,\&mut option) != -2/os_arg(2,\&mut option) != 0/' EcOptions
change_reader entryread entry kernel 's/33554432/33554433/' EcLimit
change_reader entryread entry kernel 's/buf.len() >=/buf.len() >/' EcStep
change_reader entryread entry kernel 's/vec_push(\&mut buf,c)/vec_push(\&mut buf,0)/' EcStep
change_reader entryread entry kernel 's/run(\&buf,cert)/run(\&buf,!cert)/' EcOptions
change_reader appendread append joint 's/if p.cursor == stop/if p.cursor != stop/' JaBoundary
change_reader appendread append joint 's/stops\[2\] = buf.len()/stops[2] = 0/' JaProject
change_reader appendread append joint 's/for k in 0usize\.\.3/for k in 1usize..3/' JaProject
change_reader appendread append joint 's/globals: 0/globals: 1/' JaInit
change_reader nameread name-ops kernel '/^fn add_name(/,/^}/s/let i = 4\*p.used/let i = 3*p.used/' NwSmallLayout
change_reader nameread name-ops joint '/^fn add_name(/,/^}/s/p.names,3)/p.names,4)/' NwJointLayout
change_reader nameread name-ops kernel '/^fn add_name(/,/^}/s/if theorem { 1usize/if theorem { 0usize/' NwSmallStep
change_reader nameread name-ops kernel '/^fn add_name(/,/^}/s/p.names\[i+3\] = flag/p.names[i+2] = flag/' NwSmallStep
change_reader nameread name-ops joint '/^fn add_name(/,/^}/s/p.names,start);/p.names,end);/' NwJointStep
change_reader nameread name-ops joint '/^fn add_name(/,/^}/s/p.used += 1;/p.used += 0;/' NwJointStep
change_reader nameread name-ops joint '/^fn add_name(/,/^}/s/if i ==/if i !=/' NwJointStep
change_reader nameread name-ops kernel '/^fn add_name(/,/^}/s/>= 200000/>= 300000/' NwSmallLimit
change_reader nameread name-ops joint '/^fn add_name(/,/^}/s/>= 200000/> 200000/' NwJointLimit
change_reader seekread name-seek kernel '/^fn lookup(/,/^}/s/return i;/return p.used;/' NsSmallResult
change_reader seekread name-seek joint '/^fn lookup(/,/^}/s/^    p.used$/    i/' NsJointResult
change_reader seekread name-seek kernel 's/let end = p.names\[4\*i+1\];/let end = p.names[4*i];/' NsSmallResult
change_reader seekread name-seek joint 's/let start = p.names\[3\*i\];/let start = p.names[3*i+1];/' NsJointResult
change_reader seekread name-seek kernel 's/p.used-1-i/p.used-i/' NsSmallLocalRead
change_reader seekread name-seek joint 's/p.used-1-i/p.used-i/' NsJointLocalRead
change_reader seekread name-seek kernel 's/p.names\[4\*i+2\]/p.names[4*i+3]/' NsSmallGlobalRead
change_reader seekread name-seek joint 's/p.names\[3\*i+2\]/p.names[3*i+1]/' NsJointGlobalRead
change_reader seekread name-seek kernel 's/p.names\[4\*id+3\]/p.names[4*id+2]/' NsSmallCheckRead
change_reader seekread name-seek kernel 's/p.names\[4\*id+2\]/p.names[4*id+3]/' NsSmallCheckRead
change_reader seekread name-seek kernel 's/p.names\[4\*id+3\] != 1/p.names[4*id+3] != 0/' NsSmallCheckRead
change_reader seekread name-seek joint 's/p.names\[3\*id+2\]/p.names[3*id+1]/' NsJointCheckRead
change_reader frameread framing kernel 's/stops\[markers\] = i;/stops[markers] = markers;/' BfSmallExact
change_reader frameread framing joint 's/stops\[n\] = buf.len();/stops[n] = n;/' BfJointExact
change_reader frameread framing kernel 's/if s\[i\] == 0 {/if s[i] == 1 {/' BfSmallExact
change_reader frameread framing joint 's/if c == 0 {/if c == 1 {/' BfJointExact
change_reader lexread lexing kernel 's/if v == 59 {/if v == 40 {/' BlSkipSound
change_reader lexread lexing joint 's/!= 10 {/!= 13 {/' BlCommentSound
change_reader lexread lexing kernel 's/start >= 160/start >= 161/' BlBodySound
change_reader lexread lexing joint 's/if v > 126/if v > 127/' BlBodySound
change_reader spellread spelling kernel 's/b"check"/b"checx"/' BnCheckExact
change_reader spellread spelling kernel 's/b"thm"/b"def"/' BnThmExact
change_reader spellread spelling kernel 's/b"def"/b"fed"/' BnDefExact
change_reader spellread spelling joint 's/b"check"/b"checx"/' BnJointCheckExact
change_reader spellread spelling joint 's/b"thm"/b"def"/' BnJointThmExact
change_reader spellread spelling joint 's/b"def"/b"fed"/' BnJointDefExact
change_reader spellread spelling kernel 's/x\[i\] != y\[i\]/x[i] != x[i]/' BnSmallCommon
change_reader spellread spelling joint 's/x\[i\] != y\[i\]/x[i] != x[i]/' BnJointCommon
change_reader parseread parse kernel 's/while !accept(\&s,\&mut p,41)/while !accept(\&s,\&mut p,40)/' BpArgsBounds
change_reader parseread parse kernel 's/APP,t,arg/APP,arg,t/' PrStep
change_reader parseread parse joint 's/PI,domain,codomain/PI,domain,domain/' PrArrows
change_reader parseread parse kernel 's/mode,ty,body/mode,body,ty/' PrNames
change_reader requestread requests kernel '/^fn declaration(/,/^}/s/accept(\&s,\&mut p,40)/accept(\&s,\&mut p,41)/' PqRead
change_reader requestread requests joint '/^fn declaration(/,/^}/s/accept(\&s,\&mut p,41)/accept(\&s,\&mut p,40)/' PqAdvance
change_reader requestread requests kernel '/^fn declaration(/,/^}/s/lookup(\&s,\&p,\&s\[start/lookup(\&s,\&p,\&s[pos/' PqAdvance
change_reader requestread requests joint '/^fn declaration(/,/^}/s/let ty = parse(\&s,\&mut p,\&mut g,0,0)/let ty = parse(\&s,\&mut p,\&mut g,1,0)/' PqAdvance
change_reader requestread requests kernel '/^fn declaration(/,/^}/s/let ty = parse(\&s,\&mut p,\&mut a,0,0)/let ty = parse(\&s,\&mut p,\&mut a,0,1)/' PqAdvance
change_reader scoperead scope kernel 's/let end = p.names\[4\*i+1\];/let end = p.names[4*i];/' PlSmallCompare
change_reader scoperead scope joint 's/let end = p.names\[3\*i+1\];/let end = p.names[3*i];/' PlJointCompare
change_reader scoperead scope kernel 's/p.used-1-i/p.used-i/' PlSmallPush
change_reader scoperead scope joint 's/p.used-1-i/p.used-i/' PlJointPush
change_reader scoperead scope kernel 's/p.used -= 1;/p.used -= 0;/' PlSmallRestore
change_reader scoperead scope joint 's/p.used -= 1;/p.used -= 0;/' PlJointRestore
change_reader atomread atoms kernel 's/b"Prod") { return 7/b"Prod") { return 8/' PkSmallExact
change_reader atomread atoms kernel 's/b"Nat") ||/b"Bat") ||/' PkSmallReservedExact
change_reader atomread atoms joint 's/SORT,p.sorts\[2\]/SORT,p.sorts[1]/' PkSortsExact
change_reader noderead construct joint 's/emit(\&mut g,k,x,y,0)/emit(\&mut g,k,y,x,0)/' PnGraphFields
change_reader noderead construct joint 's/LET: usize = 17;/LET: usize = 7;/' PnJoint
change_reader noderead construct kernel 's/LAM: usize = 9;/LAM: usize = 8;/' PnSmall
change_reader digitsread numerals kernel 's/name.len() > 9/name.len() > 8/' PdSmallGuards
change_reader digitsread numerals kernel 's/name\[i\]-48/name[i]-47/' PdDigitBound
change_reader digitsread numerals kernel 's/v = v\*10+/v = v*11+/' PdScanSound
change_reader digitsread numerals joint 's/name\[i\] > 57/name[i] > 58/' PdCopySound
change_reader pathread imports graph 's/a.parent == parent/a.parent == a.parent/' PhRow
change_reader pathread imports graph 's/!a.num \&\&/a.num \&\&/' PhRow
change_reader pathread imports graph 's/g.bytes\[a.start+i\] != s\[i\]/s[i] != s[i]/' PhCompare
change_reader pathread imports graph '/^pub fn imported(/,/^}/s/while id != 0/while id == 0/' PhFound
change_reader pathread imports joint 's/s\[at\] != 46/s[at] != 47/' PeRead
change_reader pathread imports joint 's/s\[at\] > 51/s[at] > 52/' PuDigitOk
change_reader pathread imports joint 's/first >= 31/first >= 32/' PuAdvance
change_reader pathread imports joint 's/s\[at\] != 44/s[at] != 45/' PuStart
change_reader pathread imports joint 's/emit(\&mut g,CST,parent,first,n)/emit(\&mut g,CST,parent,n,first)/' PeFields
change_reader pathread imports joint 's/if d == 0/if d != 0/' PeArity
change_reader pathread imports joint 's/decl(\&g,d).count != n/decl(\&g,d).count == n/' PeArity
change_reader pathread imports joint 's/let mut at = 1usize/let mut at = 0usize/' PeOk
change_reader graphread graph graph 's/if sealed { 5usize }/if sealed { 3usize }/' MaFields
change_reader graphread graph graph 's/d.value = body;/d.value = ty;/' MaFields
change_reader archiveread archive terms 's/if d.tag == 5 {/if d.tag == 4 {/' MaTheorem
change_reader archiveread archive terms 's/d.tag == 4 || d.tag == 5 {/d.tag == 4 || d.tag == 6 {/' MaOrdinary
change_reader archiveread archive terms 's/for i in 1usize\.\.graph::decls/for i in 2usize..graph::decls/' MaCoverage
change_reader archiveread archive terms 's/for id in 1usize\.\.graph::blocks/for id in 2usize..graph::blocks/' MaFamilies
change_reader archiveread archive terms 's/if declaration(\&g,\&mut l,\&mut w,i)/if declaration(\&g,\&mut l,\&mut w,i+1)/' MaSequence
change_reader archiveread archive terms 's/check(\&g,\&mut l,\&mut w,value,ty,0)?;/check(\&g,\&mut l,\&mut w,ty,ty,0)?;/' MaStep
bad_source() {
    sed "$2" "$src/../${3:-kernel}.mkt" > altered.mkt
    rc=0
    "./$1" < altered.mkt > reflected || rc=$?
    test "$rc" = 1
    if [ "$1" != reflect ]; then test ! -s reflected; fi
    count=$((count+1))
}
bad_source telescopes 's/vec_push(\&mut a.rules,ty);/vec_push(\&mut a.rules,inferred);/'
bad_source telescopes 's/(-> A B (Prod A B))/(-> A B (Prod A C))/'
bad_source reflect 's/let inferred = open_body/let inferred = unsupported/'
bad_source reflect 's/let value_ty = synth/let value_ty = head/'
bad_source recursor 's/BOUND,3,0/BOUND,4,0/'
bad_source recursor 's/APP,p3,p0/APP,missing,p0/'
bad_source recursor 's/rec_type(\&mut a,x)/rec_type(\&mut a,y)/'
bad_source evaluate 's/let m = first(\&w,a);/let m = second(\&w,a);/' terms
bad_source reductions 's/h = first(\&a,h);/h = second(\&a,h);/'
bad_source rows 's/p = a.data\[p+7\]/p = a.data[p+6]/'
bad_source rows 's/w.data\[i+6\] = 0;/w.data[i+7] = 0;/' terms
bad_source rows 's/slots\[slot\] == w.serial/slots[slot] != w.serial/' terms
bad_source frameread 's/markers != 2/markers != 1/'
bad_source lexread 's/s\[p.cursor\] != token/s[p.cursor] == token/' joint
bad_source spellread 's/x.len() != y.len()/x.len() == y.len()/'
bad_source spellread 's/x.len() != y.len()/x.len() == y.len()/' joint
bad_source parseread 's/p.cursor = saved;/p.cursor = end;/'
bad_source scoperead 's/p.names\[i+1\] = end;/p.names[i+1] = start;/'
bad_source scoperead 's/p.names\[i+1\] = end;/p.names[i+1] = start;/' joint
bad_source requestread 's/p.used != p.globals/p.used == p.globals/' joint
bad_source stateread '/let arg = parse/s/depth+1/depth+0/' joint
bad_source declread 's/level != 0/level == 0/'
bad_source declread 's/check(\&mut a,value,ty)/check(\&mut a,ty,value)/'
bad_source jdeclread 's/sealed || check/sealed \&\& check/' joint
bad_source moderead 's/if declaration(.* == None {/if true {/'
bad_source moderead 's/if !cert || markers >= 2/if !cert || markers >= 3/'
bad_source storeread 's/d.ty = ty;/d.ty = id;/' graph
bad_source limitread 's/if id > 2000000/if id > 3000000/' graph
bad_source entryread 's/os_arg(2,/os_arg(3,/'
bad_source entryread 's/None => { break; }/None => { return 0; }/'
bad_source appendread 's/for k in 0usize\.\.3/for k in 0usize..4/' joint
bad_source nameread '/^fn add_name(/,/^}/s/p.names\[i+1\] = end;/p.names[i+1] = unknown;/' kernel
bad_source nameread '/^fn add_name(/,/^}/s/Some(())/None/' joint
bad_source nameread '/^fn add_name(/,/^}/s/vec_push(\&mut p.names,flag);//' kernel
bad_source nameread '/^fn add_name(/,/^}/s/p.names\[i+2\] = t;//' joint
bad_source nameread '/^fn add_name(/,/^}/s/if !vec_try_reserve/if vec_try_reserve/' joint
bad_source nameread '/^fn add_name(/,/^}/s/>= 200000/>= 200001/' kernel
bad_source seekread '/^fn lookup(/,/^}/s/i -= 1;/i -= 2;/' kernel
bad_source seekread 's/if i < p.globals/if i <= p.globals/' joint
bad_source seekread 's/if (id != p.used)/if (id == p.used)/' joint
bad_source pathread 's/s\[at\] == 58/s[at] == 59/' joint
bad_source pathread 's/id = a.link;/id = a.parent;/' graph
bad_source atomread 's/p.used-1-i/p.used-2-i/'
bad_source noderead 's/Some(at)/Some(at+1)/' joint
bad_source digitsread 's/vec_push(\&mut a.bytes,name\[i\])/vec_push(\&mut a.bytes,name[0])/' joint
bad_source graphread 's/vec_push(\&mut g.decls,d.ty);/vec_push(\&mut g.decls,d.value);/' graph
bad_source archiveread 's/if !boundary::validate/if boundary::validate/' terms
echo "Metatheory replay rejected $count invalid inputs"
