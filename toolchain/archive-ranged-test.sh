#!/bin/sh
# Check guarded recursion, selected values and bounded element tests.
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
    "$derive" archive-coverage-v36 "$1" "$2" >"$tmp/out" || code=$?
    if [ "$code" != "$3" ]; then
        echo "Unexpected status $code for $4" >&2
        cat "$tmp/out" >&2
        exit 1
    fi
}
claim() {
    printf '%s\000sample::goal#s1.assert.1\000%s\000' "$defs" "$3" > "$tmp/input"
    run "$tmp/input" "$(pin "$tmp/input")" "$1" "$2"
    if [ "$1" = 3 ]; then
        grep -qx 'open sample::goal#s1.assert.1' "$tmp/out"
    else
        grep -q '^total 1 .* ranged 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

structure m_sample.T_View where
  f_data : List Int
  f_used : Int
deriving DecidableEq

def m_sample.sf_view : MakotoPkg.m_sample.T_View :=
  ({ f_data := List.replicate (65535 : Nat) (7 : Int), f_used := (2 : Int) } : MakotoPkg.m_sample.T_View)

def m_sample.sf_count (x0_n : Int) : Int :=
  if g0 : ((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (4 : Int)) then (if c1 : x0_n = (0 : Int) then (0 : Int) else ((2 : Int) + (MakotoPkg.m_sample.sf_count (x0_n - (1 : Int))))) else (0 : Int)
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_sample.sf_test (x0_data : List Int) : Prop :=
  if (1 : Int) = (1 : Int) then (@dite Prop ((Makoto.Seq.len x0_data) = (3 : Int)) (Classical.propDecidable _) (fun c1 => let m0 : Int := (0 : Int); let m1 : Int := (3 : Int); ∀ b1_i : Int, if c2 : (m0 ≤ b1_i) ∧ (b1_i < m1) then ((Makoto.Seq.get x0_data b1_i) < (8 : Int)) else True) (fun c1 => False)) else False

end MakotoPkg
'
defs=$base
count='(MakotoPkg.m_sample.sf_count (3 : Int)) = (6 : Int)'
view='(Makoto.Seq.subrange (MakotoPkg.m_sample.sf_view.f_data) (0 : Int) (MakotoPkg.m_sample.sf_view.f_used)) = ([(7 : Int), (7 : Int)] : List Int)'
some='match (some (3 : Int)) with | some b0_n => ((MakotoPkg.m_sample.sf_count b0_n) = (6 : Int)) | none => False'
limit='∀ b0_i : Int, (((1 : Int) ≤ b0_i) ∧ (b0_i < (3 : Int))) → ((Makoto.Seq.get ([(9 : Int), (4 : Int), (5 : Int)] : List Int) b0_i) < (8 : Int))'
test_all='MakotoPkg.m_sample.sf_test ([(7 : Int), (2 : Int), (1 : Int)] : List Int)'
claim 0 decisions "($test_all) ∧ ($count)"
claim 3 inside "$(printf '%s' "($test_all) ∧ ($count)" | sed 's/(2 : Int)/(9 : Int)/')"
claim 0 recurrence "$count"
claim 0 repeated "$view"
claim 0 selected "$some"
claim 0 interval "($count) ∧ ($limit)"
claim 0 default "($count) ∧ ((Makoto.Seq.get ([] : List Int) (0 : Int)) = (0 : Int))"
claim 3 changed "¬($count)"
claim 3 wrong-value "$(printf '%s' "$view" | sed 's/(7 : Int)/(6 : Int)/')"
claim 3 changed-input "$(printf '%s' "$some" | sed 's/(3 : Int)/(2 : Int)/')"
claim 3 wrong-interval "$(printf '%s' "($count) ∧ ($limit)" | sed 's/(1 : Int)/(0 : Int)/')"
claim 3 unbound "$(printf '%s' "$some" | sed 's/some b0_n/some b1_n/')"
claim 3 changed-default "($count) ∧ ((Makoto.Seq.get ([] : List Int) (0 : Int)) = (1 : Int))"
claim 3 outside '(MakotoPkg.m_sample.sf_count (5 : Int)) = (10 : Int)'
defs=$(printf '%s\n' "$base" | sed 's/sf_count (x0_n - (1 : Int))/sf_count x0_n/')
defs="$defs
"
claim 3 nondecreasing "$count"
defs=$(printf '%s\n' "$base" | sed 's/decreasing_by makoto_decreasing/decreasing_by unsupported/')
defs="$defs
"
claim 3 malformed "$count"
defs=$(printf '%s\n' "$base" | sed 's/(65535 : Nat)/(65536 : Nat)/')
defs="$defs
"
claim 3 list-limit "$view"

defs=$(printf '%s\n' "$base" | sed 's/else True/else False/')
defs="$defs
"
claim 3 outside-branch "($test_all) ∧ ($count)"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Range evaluation controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = c4cd6cb3df952da09dfd38adc8891a680528f8580fbe885e3377bb8b9db64771 ]
    grep -q '^total 2804 .* open 341$' "$tmp/out"
    echo 'Matched the ordered list of 341 open Norito statements.'
fi
