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
./archiveread < "$src/../terms.mkt" > archive.def
./graphread < "$src/../graph.mkt" > graph.def
for part in logic sets trace pairs telescopes naturals reductions quotient inductive propositional arithmetic evaluate \
    levels binders calculus hierarchy levelgraph interpretation conversion soundness model \
    substitution quotation recursor flow paths guards admission evaluator cache rows environment \
    signature branches locals machine witness telescopes-kt bootstrap memory status flags comparison spine names \
    declarations scan joint phases certificates head offdomain bytes framing lexing spelling parse \
    cursors sections graph archive traversal elaboration expressions parameters refinement archive-typing; do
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
    case "$part" in logic|calculus|interpretation|conversion|flow|paths|status) continue ;; esac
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
        framing/kernel|spelling/kernel)
            "./$reader" < altered.mkt > changed
            "./$reader" < "$src/../joint.mkt" >> changed ;;
        framing/joint|spelling/joint)
            "./$reader" < "$src/../kernel.mkt" > changed
            "./$reader" < altered.mkt >> changed ;;
        *) "./$reader" < altered.mkt > changed ;;
    esac
    replace_fragment "$part" "$4" "$5"
}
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
bad_source graphread 's/vec_push(\&mut g.decls,d.ty);/vec_push(\&mut g.decls,d.value);/' graph
bad_source archiveread 's/if !boundary::validate/if boundary::validate/' terms
echo "Metatheory replay rejected $count invalid inputs"
