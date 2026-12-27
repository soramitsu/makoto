#!/bin/sh
# Prove Option results using positive branch constraints and explicit aliases.
set -eu
export LC_ALL=C
derive=$1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
pin() {
    if command -v sha256sum >/dev/null 2>&1; then
        hash=$(sha256sum < "$1")
    else
        hash=$(shasum -a 256 < "$1")
    fi
    echo "$hash" | cut -d' ' -f1
}
run() {
    code=0
    "$derive" archive-coverage-v12 "$1" "$2" >"$tmp/out" || code=$?
    if [ "$code" != "$3" ]; then
        echo "Unexpected status $code for $4" >&2
        cat "$tmp/out" >&2
        exit 1
    fi
}
defs='namespace MakotoPkg

def m_sample.sf_valid (x1_n : Int) (x1_out : List Int) : Prop :=
  ((0 : Int) ≤ x1_n) ∧ (x1_n ≤ (Makoto.Seq.len x1_out))

end MakotoPkg
'
claim() {
    printf '%s\000sample::goal#s1.assert.1\000%s\000' "$defs" "$3" > "$tmp/input"
    run "$tmp/input" "$(pin "$tmp/input")" "$1" "$2"
    if [ "$1" = 3 ]; then
        grep -qx 'open sample::goal#s1.assert.1' "$tmp/out"
    else
        grep -q '^total 1 .* contextual 1 open 0$' "$tmp/out"
    fi
}
amount='x0_n = (3 : Int)'
bytes='x0_src = (List.replicate (3 : Nat) (0 : Int))'
length='(Makoto.Seq.len cw1_0) = (Makoto.Seq.len x0_src)'
alias1='t0_0 = cr1'
alias2='x0_result = t0_0'
relation='b0_n = ((1 : Int) + (2 : Int))'
error='((1 : Int) + (2 : Int)) > (Makoto.Seq.len cw1_0)'
value='(some (3 : Int))'
empty='(none : Option Int)'
prove() {
    claim "$1" "$2" "∀ (x0_src : List Int) (cw1_0 : List Int) (cr1 : Option Int) (cr2 : Option Int) (t0_0 : Option Int) (x0_result : Option Int) (x0_n : Int),
  (h1 : $bytes) →
  (h2 : $length) →
  (h3 : match cr1 with | some b0_n => ($3) | none => ($4)) →
  (h4 : $alias1) →
  (h5 : $alias2) →
  (h6 : $amount) →
  x0_result = $5"
}
prove 0 success "$relation" "$error" "$value"
prove 3 wrong-result "$relation" "$error" '(some (4 : Int))'
prove 3 wrong-constructor "$relation" "$error" "$empty"
prove 3 missing-proof "$relation" 'True' "$value"
prove 3 unknown-value 'True' "$error" "$value"
prove 3 hidden-equality "($relation) ∨ True" "$error" "$value"
prove 3 negated-equality "¬($relation)" "$error" "$value"
prove 3 false-guard "False → ($relation)" "$error" "$value"
prove 3 false-guard-other "$relation" "False → ($error)" "$value"
prove 0 assigned-integer 'b0_n = x0_n' "$error" "$value"
amount='(x0_n = (3 : Int)) ∨ True'
prove 3 hidden-integer 'b0_n = x0_n' "$error" "$value"
amount='x0_n = (3 : Int)'
alias2='(x0_result = t0_0) ∨ True'
prove 3 hidden-alias "$relation" "$error" "$value"
alias2='x0_result = t0_0'
alias1='t0_0 = cr2'
prove 3 wrong-match "$relation" "$error" "$value"
alias1='t0_0 = x0_result'
prove 3 circular "$relation" "$error" "$value"
alias1='t0_0 = cr1'
length='((Makoto.Seq.len cw1_0) = (Makoto.Seq.len x0_src)) ∨ True'
prove 3 hidden-length "$relation" "$error" "$value"
length='(Makoto.Seq.len cw1_0) = (Makoto.Seq.len x0_src)'
bytes='x0_src = (List.replicate (2 : Nat) (0 : Int))'
prove 3 short "$relation" "$error" "$value"
bytes='x0_src = (List.replicate (3 : Nat) (0 : Int))'
guard='b0_n ≤ (Makoto.Seq.len cw1_0)'
prove 0 disjoint "((4 : Int) ≤ b0_n) ∧ ($guard)" 'True' "$empty"
prove 0 strict "((3 : Int) < b0_n) ∧ ($guard)" 'True' "$empty"
prove 3 shared-boundary "((3 : Int) ≤ b0_n) ∧ ($guard)" 'True' "$empty"
prove 3 overlap "((2 : Int) < b0_n) ∧ ($guard)" 'True' "$empty"
prove 3 conditional "((4 : Int) ≤ b0_n) → ($guard)" 'True' "$empty"
prove 3 disjunction "((4 : Int) ≤ b0_n) ∨ ($guard)" 'True' "$empty"
prove 3 different-input "((4 : Int) ≤ b0_n) ∧ (x0_n ≤ (Makoto.Seq.len cw1_0))" 'True' "$empty"
prove 0 contradiction '((Makoto.Seq.len cw1_0) = (1 : Int)) ∧ True' 'True' "$empty"
prove 0 definition '((4 : Int) ≤ b0_n) ∧ (MakotoPkg.m_sample.sf_valid b0_n cw1_0)' 'True' "$empty"
prove 3 definition-boundary '((3 : Int) ≤ b0_n) ∧ (MakotoPkg.m_sample.sf_valid b0_n cw1_0)' 'True' "$empty"
prove 3 missing-definition '((4 : Int) ≤ b0_n) ∧ (MakotoPkg.m_sample.sf_other b0_n cw1_0)' 'True' "$empty"
defs=$(printf '%s' "$defs" | sed 's/x1_n ≤ (Makoto.Seq.len/x1_n ≥ (Makoto.Seq.len/')
defs="$defs
"
prove 3 changed-definition '((4 : Int) ≤ b0_n) ∧ (MakotoPkg.m_sample.sf_valid b0_n cw1_0)' 'True' "$empty"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Context controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 612c9244cc0ed65a23467b8f6232aa2928b8a34ac2ac74924cccf4f92676943e ]
    grep -q '^total 2804 .* open 560$' "$tmp/out"
    echo 'Matched the ordered list of 560 open Norito statements.'
fi
