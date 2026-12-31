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
./telread < dependent.c > loader-read.def
./primread < dependent.c > loader-lookup.def
./primread ops < dependent.c > invert-c-code.def
./nodestore < dependent.c > invert-e-code.def
./headread < dependent.c > invert-h-code.def
./headread let < dependent.c > invert-j-code.def
./headread replace < dependent.c > invert-k-code.def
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
    invert-k-children invert-k-return invert-k-advance invert-k-opens invert-k-sound invert-k-example; do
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
        telread) part=loader-read ;;
        primread) part=loader-lookup ;;
        nodestore) part=invert-e-code ;;
        headread) part=invert-h-code ;;
        letread) part=invert-j-code ;;
        replread) part=invert-k-code ;;
        *) exit 2 ;;
    esac
    sed "$2" dependent.c > altered.c
    if [ "$1" = letread ]; then
        ./headread let < altered.c > changed
    elif [ "$1" = replread ]; then
        ./headread replace < altered.c > changed
    else
        "./$1" < altered.c > changed
    fi
    replace_fragment "$part" "$2" "$3"
}
bad_runtime() {
    sed "$2" dependent.c > altered.c
    if cmp -s dependent.c altered.c; then echo "No change for $2" >&2; exit 1; fi
    rc=0
    "./$1" < altered.c > changed || rc=$?
    test "$rc" = 1 && test ! -s changed || { echo "Expected reader refusal for $2" >&2; exit 1; }
    count=$((count+1))
}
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
