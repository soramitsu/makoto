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
for part in guards flags names; do cmp "$part.def" "$src/$part.proof"; done
./telescopes < "$src/../kernel.mkt" > telescopes.def
./recursor < "$src/../kernel.mkt" > recursor.def
./evaluate < "$src/../terms.mkt" > evaluate.def
./jointread < "$src/../joint.mkt" > joint.def
./reductions < "$src/../kernel.mkt" > reductions.def
./rows < "$src/../kernel.mkt" > rows.def
./rows < "$src/../terms.mkt" >> rows.def
for part in logic sets trace pairs telescopes naturals reductions quotient inductive propositional arithmetic evaluate \
    levels binders calculus hierarchy levelgraph interpretation conversion soundness model \
    substitution quotation recursor flow paths guards admission evaluator cache rows environment \
    signature branches locals machine bootstrap memory status flags comparison spine names declarations joint; do
    if [ -f "$part.def" ]; then
        printf '; begin %s\n' "$part" >> derivations
        cat "$part.def" >> derivations
        printf '; end %s\n' "$part" >> derivations
    fi
    case "$part" in guards|flags|names) continue ;; esac
    cat "$src/$part.proof" >> derivations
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
mutate pending '/^(def McPending /s/Prop d))/Prop b))/'
mutate future '/^(def MxStep /,/^(def MxClosed/s/(MxComplete D g read s)/(MxComplete D g read t)/'
mutate stale '/^(def MmSort /,/^(thm MmAdvance/s/(read v z)/(read u z)/'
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
change_type() {
    source_file=kernel
    reader_arg=
    case "$2" in
        Ts*) fragment=telescopes ;;
        Rc*) fragment=recursor ;;
        Rd*) fragment=reductions ;;
        Ev*) fragment=evaluate source_file=terms ;;
        Mg*) fragment=flags source_file=terms reader_arg=cache ;;
        Md*) fragment=names reader_arg=names ;;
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
echo "Metatheory replay rejected $count invalid inputs"
