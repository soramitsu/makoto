#!/bin/sh
# The checker receives the caller's checks in a separately framed section.
set -eu
export LC_ALL=C
tmp=$1
src=$2
cd "$tmp"
count=0
reject() {
    code=0
    ./dependent cert < broken > out 2> err || code=$?
    if [ "$code" != 1 ] || [ -s out ]; then
        echo "Unexpected acceptance or error status $code for $1" >&2
        exit 1
    fi
    count=$((count+1))
}
cat > small <<'DATA'
(def apply (Pi A Type B (-> A Type) (-> (Pi x A (B x)) (Pi x A (B x))))
  (fn A Type B (-> A Type) f (Pi x A (B x)) x A (f x)))
(thm keep (Pi A Type x A y A (Eq A ((fn z A x) y) x))
  (fn A Type x A y A (refl A x)))
(thm beta (Eq Nat ((fn x Nat (fn x Nat x)) 12 4) 4) (refl Nat 4))
(thm count (Pi n Nat (Eq Nat (add 0 n) n))
  (ind (fn n Nat (Eq Nat (add 0 n) n)) (refl Nat 0)
    (fn n Nat h (Eq Nat (add 0 n) n) (cong Nat Nat succ (add 0 n) n h))))
(def P (-> Nat Prop) (fn i Nat (Eq Nat i 2)))
(def two (Sub Nat P) (pack Nat P 2 (refl Nat 2)))
(thm valTest (Eq Nat (val Nat P two) 2) (sat Nat P two))
(thm elim (Pi v (Sub Nat P) (Eq Nat (val Nat P v) 2))
  (subInd Nat P (fn v (Sub Nat P) (Eq Nat (val Nat P v) 2))
     (fn n Nat h (P n) h)))
(def triple (Prod Nat (Prod Nat Nat)) (mkPair Nat (Prod Nat Nat) 3 (mkPair Nat Nat 4 5)))
(thm third (Eq Nat (snd Nat Nat (snd Nat (Prod Nat Nat) triple)) 5) (refl Nat 5))
(def build (Pi A Type B Type (-> (Prod A B) (Prod A B)))
  (fn A Type B Type p (Prod A B) (mkPair A B (fst A B p) (snd A B p))))
(thm rebuild (Pi A Type B Type p (Prod A B) (Eq (Prod A B) (build A B p) p))
  (fn A Type B Type
    (prodInd A B (fn p (Prod A B) (Eq (Prod A B) (build A B p) p))
      (fn a A b B (refl (Prod A B) (mkPair A B a b))))))
DATA
cat > goals <<'DATA'
(check keep (Pi A Type x A y A (Eq A x x)))
(check beta (Eq Nat 4 4))
(check count (Pi n Nat (Eq Nat (add 0 n) n)))
(check valTest (Eq Nat 2 2))
(check elim (Pi v (Sub Nat P) (P (val Nat P v))))
(check third (Eq Nat 5 5))
(check rebuild (Pi A Type B Type p (Prod A B) (Eq (Prod A B) (build A B p) p)))
DATA
bundle() {
    cat statements
    printf '\000'
    cat "$1"
    printf '\000'
    cat "$2"
}
bundle small goals > good
./dependent cert < good > checked
grep -q '7 checked conclusions' checked
for edit in 's/refl A x/refl A y/' 's/fn x Nat (fn x Nat x)/fn x Nat (fn y Nat x)/' \
    's/(pack Nat P 2/(pack Nat P 3/' 's/(refl Nat 4)/(refl Nat 12)/' \
    's/(sat Nat P two)/(sat Nat P 2)/' 's/(cong Nat Nat succ/(cong Nat Nat (add 2)/' \
    's/h (P n) h/h (P n) (refl Nat 2)/' 's/(fn A Type B/(fn A Prop B/' \
    's/snd Nat Nat (snd/fst Nat Nat (snd/' 's/(mkPair A B a b)/(mkPair A B b a)/'; do
    sed "$edit" small > bad
    if cmp -s small bad; then echo "Ineffective edit $edit" >&2; exit 1; fi
    bundle bad goals > broken
    reject "$edit"
done
while read -r bad; do
    cat small > with
    printf '%s\n' "$bad" >> with
    bundle with goals > broken
    reject "$bad"
done <<'DATA'
(axiom miracle False)
(thm loop False loop)
(thm wrong False (refl Nat 2))
(thm data Nat 0)
(def self Type Type)
(def illegal Type Propagated)
(def second Type1 Type1)
(def alpha (Pi A Type A) (fn A Type x A x))
(def assume (-> False Nat) (fn h False (h Nat)))
(def Eq Prop False)
(def Nat Prop False)
(def erase Nat (let discarded (succ Prop) 0))
(def cycle Nat (let x x x))
(def z Nat (val Nat P (pack Nat P 0 (refl Nat 0))))
(def z Nat (fst Nat Nat two))
(def z Nat (snd Nat Nat triple))
(def z Nat (val Nat P (mkPair Nat Nat 2 2)))
(def z Nat (prodInd Nat Nat (fn p (Prod Nat Nat) Nat) (fn x Nat y Nat x) (mkPair Nat Nat 1 2)))
(def imp Prop (Pi illegal 0 Prop))
(def f (-> Nat Nat) (fn n Nat k Nat n))
(def bad Nat (rec (fn k Nat Nat) 0 (fn n Nat h Prop 1) 0))
(thm badEq (Eq Nat 1 2) (proofIrrel (Eq Nat 0 0) (refl Nat 0) (refl Nat 0)))
(check count (Pi n Nat (Eq Nat (add 0 n) n)))
(def bad Nat 1000000000)
DATA
printf '(check count (Pi n Nat (Eq Nat (add 0 n) 0)))\n' > wrong
bundle small wrong > broken
reject changed-conclusion
cat small > with
printf '%s\n' '(def alias (Eq Nat 4 4) beta)' >> with
bundle with goals > alias-cert
./dependent cert < alias-cert > checked
printf '%s\n' '(check alias (Eq Nat 4 4))' > wrong
bundle with wrong > broken
reject definition-as-theorem
# Replay the identity from meta/witness.proof with no external
# vocabulary. A repeated request has its own position. A failure in
# either position must keep the entire certificate open.
printf '%s\n' '(thm identity (Pi P Prop p P P) (fn P Prop p P p))' > identity
printf '%s\n' '(check identity (Pi Q Prop (-> Q Q)))' > request
printf '%s\n' '(check identity (Pi Q Prop Q))' > false-request
{
    printf '\000'
    cat identity
    printf '\000'
    cat request request
} > identity-cert
./dependent cert < identity-cert > checked
grep -q '^makoto-dependent/1: 1 theorems, 0 definitions, 2 checked conclusions$' checked
# In plain mode checks can be interleaved with declarations. An alias
# shares the handle of the proof but is still a definition.
./dependent < identity > checked
grep -q '^makoto-dependent/1: 1 theorems, 0 definitions, 0 checked conclusions$' checked
# Exercise the generated main with otherwise valid data. Distinguish
# usage rejection, an ordinary proof refusal and the I/O check exit.
entry_status() {
    expected=$1
    shift
    rc=0
    ./dependent "$@" > entry-out 2> entry-err || rc=$?
    if [ "$rc" != "$expected" ] || [ -s entry-out ]; then
        echo "Entry returned $rc for [$*], expected $expected and no output" >&2
        exit 1
    fi
}
for option in '' cer cere certx cert0000 cert00000; do
    entry_status 2 "$option" < identity
done
entry_status 2 cert '' < identity-cert
entry_status 2 cert 123456789 < identity-cert
entry_status 1 < /dev/null
entry_status 101 <&-
grep -q 'Makoto runtime check failed' entry-err
# The input size comparison precedes reservation. Whitespace keeps
# the same theorem valid all the way to the last permitted byte.
dd if=/dev/zero bs=1048576 count=32 2>/dev/null | tr '\000' ' ' > at-limit
dd if=identity of=at-limit conv=notrunc 2>/dev/null
test "$(wc -c < at-limit)" -eq 33554432
./dependent < at-limit > entry-out
cmp checked entry-out
printf ' ' >> at-limit
entry_status 1 < at-limit
echo 'Dependent entry checked option handling, read errors and the 33554432 byte limit'
printf '%s\n' '(def alias (Pi P Prop p P P) identity)' > plain-alias
printf '%s\n' '(thm later (Pi P Prop p P P) alias)' > plain-later
printf '%s\n' '(check later (Pi P Prop (-> P P)))' > plain-check
cat identity request plain-alias plain-later plain-check request > plain
./dependent < plain > checked
grep -q '^makoto-dependent/1: 2 theorems, 1 definitions, 3 checked conclusions$' checked
plain_count=0
reject_plain() {
    code=0
    ./dependent < broken > out 2> err || code=$?
    if [ "$code" != 1 ] || [ -s out ]; then
        echo "Unexpected plain result $code for $1" >&2
        exit 1
    fi
    plain_count=$((plain_count+1))
}
cat identity-cert > broken
reject_plain framed-input
printf '%s\n' '(def identity (Pi P Prop p P P) (fn P Prop p P p))' > broken
reject_plain no-theorem
cat identity request plain-alias plain-check plain-later > broken
reject_plain forward-reference
cat plain false-request > broken
reject_plain false-after-insertion
cat identity request identity > broken
reject_plain duplicate-after-check
cat identity plain-alias > broken
printf '%s\n' '(check alias (Pi Q Prop (-> Q Q)))' >> broken
reject_plain definition-at-sealed-handle
# Exercise both product comparisons, including the zero codomain.
# A local can have a type whose head only becomes a sort after
# beta reduction or let expansion. Exercise both PI reads and the
# LAM domain read, including a beta redex with a local argument.
cat > products <<'DATA'
(def ZeroBody Prop (Pi P Prop P))
(def HigherDomain Type1 (Pi A Type Prop))
(def HigherBody Type1 (Pi P Prop Type))
(def EqualLevels Type (Pi P Prop Prop))
(def ReducedBody Prop (Pi P ((fn X Type X) Prop) P))
(def ReducedDomain Prop (Pi P ((fn X Type X) Prop) (Pi x P P)))
(def LetBody Prop (Pi P (let T Prop T) P))
(def LocalBeta Type1 (Pi P Type (Pi Q ((fn X Type Type) P) Q)))
(def ReducedLambda (Pi P ((fn X Type X) Prop) (-> P P)) (fn P ((fn X Type X) Prop) x P x))
DATA
cat products identity request > product-stream
./dependent < product-stream > product-report
grep -qx 'makoto-dependent/1: 1 theorems, 9 definitions, 1 checked conclusions' product-report
while read -r item expected changed level; do
    sed "s/(def $item $expected /(def $item $changed /" product-stream > broken
    if cmp -s product-stream broken; then exit 1; fi
    reject_plain "$item"
    grep -q "^open dependent obligation $item at line " err
    grep -qx "inferred Sort$level" err
done <<'CASES'
ZeroBody Prop Type 0
HigherDomain Type1 Type 2
HigherBody Type1 Type 2
EqualLevels Type Type1 1
ReducedBody Prop Type 0
ReducedDomain Prop Type 0
LetBody Prop Type 0
LocalBeta Type1 Type 2
CASES
sed 's/(fn P ((fn X Type X) Prop) x P x)/(fn P ((fn X Type X) Prop) x P P)/' product-stream > broken
if cmp -s product-stream broken; then exit 1; fi
reject_plain ReducedLambda
grep -q '^open dependent obligation ReducedLambda at line ' err
echo "Dependent kernel rejected $plain_count invalid plain streams"
for order in first last; do
    {
        printf '\000'
        cat identity
        printf '\000'
        if [ "$order" = first ]; then cat false-request request
        else cat request false-request; fi
    } > broken
    reject "false-$order"
done
{
    cat identity request
    printf '\000\000'
    cat request
} > broken
reject query-in-library
{
    printf '\000'
    cat identity request
    printf '\000'
    cat request
} > broken
reject query-in-evidence
printf '(def extra Type Nat)\n' > wrong
bundle small wrong > broken
reject injected-definition
bundle small /dev/null > broken
reject missing-goal
cat good good > broken
reject extra-section
cat "$src/base.proof" small goals > broken
reject no-boundaries
printf '(thm bad False ;' > bad
bundle bad goals > broken
reject comment-at-boundary
printf ';' > bad
bundle bad goals > broken
reject comment-hiding-goals
# An implication containing the requested proposition still has a premise.
printf '(thm CubicForAll (-> CubicReciprocity CubicReciprocity) (fn h CubicReciprocity h))\n' > bad
bundle bad "$src/cubic.goal" > broken
reject conditional
printf '(thm SquareForAll (SquareExact 2) (refl Nat 1))\n' > bad
bundle bad "$src/square.goal" > broken
reject bounded
printf '(thm EulerForAll (CbPent 0) (refl Nat 0))\n' > bad
bundle bad "$src/euler.goal" > broken
reject bounded-euler
# Keep proofs, mutate mathematical content.
for edit in 's/(CbR 46)/(CbR 45)/' 's/(use d m (add n m)/(use d m (add m m)/' \
    's/(R 12) h/(R 11) h/' 's/(E (SquareRoots p) 2)/(E (SquareRoots p) 1)/' \
    's/(finish 5 e (miss/(finish 5 e (hit/' 's/(TrDeltaCount (Rep p y)/(TrDeltaCount (Rep p x)/' \
    's/(EuL (succ j) f)/(EuL j f)/' 's/(EuSign (succ x) (EuPair/(EuSign x (EuPair/' \
    's/(add a (mul 23 d))/(add a (mul 22 d))/' 's/(eXor (EuWeight k) (EuWeight l)/(eXor (EuWeight k) (EuWeight k)/' \
    's/(M d d) (sqCast F Z I A 23)/(M d d) (sqCast F Z I A 22)/' \
    's/(SpDiv F C M 2 a)/(SpDiv F C M 5 a)/' \
    's/(M (Q k) (C (mul 6 p)))/(M (Q k) (C (mul 5 p)))/' \
    's/(CuFirst p hp (SpPair p)/(CuFirst 2 hp (SpPair p)/' \
    's/(CubicFromSplit h RootsExist)/(CubicFromSplit h RootsInert)/' \
    's/(CySigma (CySigma (CySigma x)))/(CySigma (CySigma x))/' \
    's/(CyNorm x) (ZiMul (ZiMul (ZiCast n) (ZiCast n)) m)/(CyNorm x) (ZiMul (ZiCast n) m)/' \
    's/(CyPlus x (CyConj x)) (CyInteger (CyTrace x))/(CyPlus x x) (CyInteger (CyTrace x))/' \
    's/(T (CbRoots p) (CbRef t) 1/(T (CbRoots p) (CbRef t) 3/'; do
    sed "$edit" library > bad
    if cmp -s library bad; then echo "Ineffective edit $edit" >&2; exit 1; fi
    bundle bad "$src/reductions.goal" > broken
    reject "$edit"
done
echo "Dependent kernel rejected $count invalid certificates"
