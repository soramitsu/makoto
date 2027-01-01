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
    invert-zw-read invert-zw-result invert-zw-call invert-zw-follow; do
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
