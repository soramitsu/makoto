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
for part in scope atoms construct numerals; do
    : > "$part.def"
done
for source in kernel joint; do
    ./scoperead < "$src/../$source.mkt" >> scope.def
    ./atomread < "$src/../$source.mkt" >> atoms.def
    ./noderead < "$src/../$source.mkt" >> construct.def
    ./digitsread < "$src/../$source.mkt" >> numerals.def
done
./archiveread < "$src/../terms.mkt" > archive.def
./graphread < "$src/../graph.mkt" > graph.def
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
    plain-run entry append; do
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
        framing/kernel|spelling/kernel|scope/kernel|atoms/kernel|construct/kernel|numerals/kernel)
            "./$reader" < altered.mkt > changed
            "./$reader" < "$src/../joint.mkt" >> changed ;;
        framing/joint|spelling/joint|scope/joint|atoms/joint|construct/joint|numerals/joint)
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
bad_source pathread 's/s\[at\] == 58/s[at] == 59/' joint
bad_source pathread 's/id = a.link;/id = a.parent;/' graph
bad_source atomread 's/p.used-1-i/p.used-2-i/'
bad_source noderead 's/Some(at)/Some(at+1)/' joint
bad_source digitsread 's/vec_push(\&mut a.bytes,name\[i\])/vec_push(\&mut a.bytes,name[0])/' joint
bad_source graphread 's/vec_push(\&mut g.decls,d.ty);/vec_push(\&mut g.decls,d.value);/' graph
bad_source archiveread 's/if !boundary::validate/if boundary::validate/' terms
echo "Metatheory replay rejected $count invalid inputs"
