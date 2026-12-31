#!/bin/sh
# Negative controls on the private Euler copy prepared by check.sh.
set -eu
cd "${1:?private directory required}"
export LC_ALL=C
prefix=inductive-prefix.ndjson
ops=inductive-ops.ndjson
bad=inductive-change.ndjson
log=inductive-control.txt

# This prefix ends immediately after the first nested datatype. It is
# a closed declaration set containing all primitives and is itself
# checked before introducing any mutations. No proof pin is changed.
head -n 10383 euler.ndjson > "$prefix"
./inductive "$prefix" > "$log"
./terms "$prefix" > "$log"

reject_change() {
    checker=$1
    diagnostic=$2
    if "./$checker" "$bad" > "$log" 2>&1; then
        echo "$checker accepted $label" >&2
        exit 1
    else
        rc=$?
    fi
    if [ "$rc" -ne 1 ] || ! grep -Fq "$diagnostic" "$log"; then
        echo "$checker gave an unexpected result for $label" >&2
        cat "$log" >&2
        exit 1
    fi
}

mutate_graph() {
    label=$1
    sed "$2" "$prefix" > "$bad"
    if cmp -s "$bad" "$prefix"; then
        echo "No fixture change for $label" >&2
        exit 1
    fi
    reject_change inductive "$3"
    if [ "$#" -ge 4 ]; then reject_change terms "$4"; fi
}

primitive='Primitive boundary rejected'
mutate_graph duplicate-name '152s/"str":"Quot"/"str":"Iff"/' 'Invalid graph'
mutate_graph cyclic-domain '406s/"type":304/"type":305/' 'Invalid graph'
mutate_graph choice-name '148s/"str":"choice"/"str":"different"/' "$primitive"
mutate_graph quotient-kind '190s/"kind":"lift"/"kind":"ind"/' "$primitive"
mutate_graph quotient-universes '190s/\[12,33\]/[33,12]/' "$primitive"
mutate_graph quotient-sound '225s/"type":170/"type":113/' "$primitive" 'Unsupported primitive'
mutate_graph equality-indices '109s/"numIndices":1/"numIndices":2/g' "$primitive"
mutate_graph successor-fields '436s/"name":69,"numFields":1/"name":69,"numFields":2/' "$primitive"
mutate_graph string-constructor '9873s/"ofByteArray"/"different"/' "$primitive"
mutate_graph string-encoding '9835s/"type":7823/"type":7822/' "$primitive"
mutate_graph early-string '506s/"natVal":"0"/"strVal":"early"/' "$primitive"
mutate_graph family-arity '346s/"name":49,"numIndices":0/"name":49,"numIndices":1/' 'check 2'
mutate_graph method-result '415s/"arg":310/"arg":3/' 'check 6'
mutate_graph recursive-argument '430s/"arg":16/"arg":3/' 'check 7'
mutate_graph successor-rule '436s/"rhs":331/"rhs":321/' 'check 7' 'Open inductive family Nat'
mutate_graph nested-rule '10383s/"rhs":8179/"rhs":8141/' 'check 26' 'Open inductive family Lean.Syntax'

# Change only the proof of reflects_decide. These checks deliberately
# bypass the archive digest, with the original theorem statement intact.
for edit in '2820s/"value":2156/"value":0/' '2817s/"idx":1/"idx":0/' \
    '2817s/"idx":1/"idx":2/' '2818s/"type":2122/"type":0/'; do
    label="ill-typed proof $edit"
    sed "$edit" "$prefix" > "$bad"
    if cmp -s "$bad" "$prefix"; then echo "No change for $label" >&2; exit 1; fi
    reject_change terms 'reflects_decide'
done

# Rename the original operations without changing their references.
# The replacement Nat.add and Nat.mul are both constant zero. The
# multiplication equations hold relative to this replacement addition,
# which itself fails the equations for addition. Computation must follow
# those definitions, including at the closed application mul 1 1.
sed -e '1254s/"in":222,"str":{"pre":67,"str":"add"/"in":222,"str":{"pre":67,"str":"originalAdd"/' \
    -e '1199s/"in":198,"str":{"pre":67,"str":"mul"/"in":198,"str":{"pre":67,"str":"originalMul"/' \
    "$prefix" > "$ops"
cat >> "$ops" <<'MUTATION'
{"in":1779,"str":{"pre":67,"str":"add"}}
{"in":1780,"str":{"pre":67,"str":"mul"}}
{"in":1781,"str":{"pre":0,"str":"CheckUnqualifiedMul"}}
{"ie":8294,"lam":{"binderInfo":"default","body":307,"name":0,"type":304}}
{"ie":8295,"lam":{"binderInfo":"default","body":8294,"name":0,"type":304}}
{"def":{"all":[1779],"hints":{"regular":1},"levelParams":[],"name":1779,"safety":"safe","type":1003,"value":8295}}
{"def":{"all":[1780],"hints":{"regular":1},"levelParams":[],"name":1780,"safety":"safe","type":1003,"value":8295}}
{"const":{"name":1780,"us":[]},"ie":8296}
{"app":{"arg":1047,"fn":8296},"ie":8297}
{"app":{"arg":1047,"fn":8297},"ie":8298}
{"app":{"arg":304,"fn":83},"ie":8299}
{"app":{"arg":8298,"fn":8299},"ie":8300}
{"app":{"arg":307,"fn":8300},"ie":8301}
{"app":{"arg":304,"fn":2332},"ie":8302}
{"app":{"arg":307,"fn":8302},"ie":8303}
{"thm":{"all":[1781],"levelParams":[],"name":1781,"type":8301,"value":8303}}
MUTATION
./terms "$ops" > "$log" 2>&1 || { cat "$log" >&2; exit 1; }
sed '10384,$s/"arg":307,"fn":830/"arg":1047,"fn":830/' "$ops" > "$bad"

label=uncertified-multiplication
reject_change terms 'CheckUnqualifiedMul'
# A small joint proof uses an actual imported equality and a local let.
# No parser error, missing source proof or type mismatch may pass.
joint_fixture() {
    printf '%s\n\000' '(def N Type @Nat)'
    printf '%s\n\000' "$1"
    printf '%s\n' "$2"
}
lemma='(thm test (Pi n N (@Eq:1 N n n)) (fn n N (let u n (@Eq.refl:1 N u))))'
goal='(check test (Pi z N (@Eq:1 N z z)))'
joint_fixture "$lemma" "$goal" > good
./terms "$prefix" joint < good > "$log" || { cat "$log" >&2; exit 1; }
grep -Fq '1 required conclusions' "$log"
for edit in 's/@Eq.refl:1/@Eq.refl:0/' 's/@Eq.refl:1/@Eq.refl/' \
    's/@Eq.refl:1/@unavailable/' 's/u n (/u 2 (/' 's/u n (/u (N n) (/' \
    's/N z z/N z 1/' 's/(@Eq.refl:1 N u)/test/' 's/(check test/(def test/'; do
    # Edit the individual text sections, keeping the NUL framing intact.
    changed=$(printf '%s\n' "$lemma" | sed "$edit")
    claim=$(printf '%s\n' "$goal" | sed "$edit")
    joint_fixture "$changed" "$claim" > broken
    if cmp -s good broken; then echo "Ineffective change $edit" >&2; exit 1; fi
    rc=0
    ./terms "$prefix" joint < broken > "$log" 2>&1 || rc=$?
    if [ "$rc" != 1 ]; then echo "Bad joint replay status $rc for $edit" >&2; exit 1; fi
done
echo 'Primitive, inductive, term, arithmetic and joint rejection controls passed'
