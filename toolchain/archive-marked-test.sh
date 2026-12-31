#!/bin/sh
# Check matching, guard and prefix conditions.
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
    "$derive" archive-coverage-v85 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* marked 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

structure m_unit.T_Region where
  f_start : Int
  f_end : Int
deriving DecidableEq

def m_unit.sf_valid (x0_d : List Int) (x0_i : Int) (x0_j : Int) : Prop :=
  x0_i < x0_j

def m_unit.sf_hash (x0_d : List Int) : Int :=
  Makoto.Seq.len x0_d

def m_unit.sf_digit (x0_h : Int) (x0_k : Int) : Int :=
  x0_h + x0_k

def m_unit.sf_shape (x0_tag : List Int) (x0_candidate : List Int) : Prop :=
  (((((((Makoto.Seq.len x0_tag) + (1 : Int)) < ((Makoto.Seq.len x0_candidate) - (5 : Int))) ∧ ((Makoto.Seq.get x0_candidate (Makoto.Seq.len x0_tag)) = (58 : Int))) ∧ ((Makoto.Seq.get x0_candidate ((Makoto.Seq.len x0_candidate) - (5 : Int))) = (35 : Int))) ∧ ((Makoto.Seq.subrange x0_candidate (0 : Int) (Makoto.Seq.len x0_tag)) = x0_tag)) ∧ (MakotoPkg.m_unit.sf_valid x0_candidate (0 : Int) ((Makoto.Seq.len x0_candidate) - (5 : Int)))) ∧ (∀ b1_i : Int, (((0 : Int) ≤ b1_i) ∧ (b1_i < (4 : Int))) → ((Makoto.Seq.get x0_candidate ((((Makoto.Seq.len x0_candidate) - (5 : Int)) + (1 : Int)) + b1_i)) = (MakotoPkg.m_unit.sf_digit (MakotoPkg.m_unit.sf_hash (Makoto.Seq.subrange x0_candidate (0 : Int) ((Makoto.Seq.len x0_candidate) - (5 : Int)))) b1_i)))

end MakotoPkg
'
defs=$base
mod=MakotoPkg.m_unit
ty="$mod.T_Region"
vars="∀ (x0_tag : List Int) (x0_data : List Int) (x0_out : Option $ty) (x0_pair : $ty) (x0_pos : Int) (x0_i : Int) (x0_j : Int) (x0_size : Int) (x0_end : Int) (x0_start : Int) (x0_byte : Int) (x0_ref : Int) (x0_hash : Int) (x0_bad : Bool) (x0_flag : Bool) (x0_valid : Bool),"
goal="match x0_out with | some b0_r => (((($mod.sf_shape x0_tag x0_data) ∧ (b0_r.f_start = ((Makoto.Seq.len x0_tag) + (1 : Int)))) ∧ (b0_r.f_start < b0_r.f_end)) ∧ ((b0_r.f_end + (5 : Int)) = (Makoto.Seq.len x0_data))) | none => (¬($mod.sf_shape x0_tag x0_data))"
none="  (h1 : x0_out = (none : Option $ty)) →"
error='  (h2 : x0_bad = (decide (x0_byte ≠ x0_ref))) →
  (h3 : x0_bad = true) →
  (h4 : x0_byte = (Makoto.Seq.get x0_data x0_pos)) →'
length='  (h5 : x0_end = ((Makoto.Seq.len x0_data) - (5 : Int))) →'
hash="  (h6 : x0_hash = ($mod.sf_hash (Makoto.Seq.subrange x0_data (0 : Int) x0_end))) →"
valid="  (h7 : (x0_valid = true) ↔ ($mod.sf_valid x0_data (0 : Int) x0_end)) →"
tag="$vars
$none
$error
  (h8 : ((0 : Int) ≤ x0_pos) ∧ (x0_pos < (Makoto.Seq.len x0_tag))) →
  (h9 : x0_ref = (Makoto.Seq.get x0_tag x0_pos)) →
  $goal"
digit="$vars
$none
$error
$length
$hash
  (h8 : ((0 : Int) ≤ x0_i) ∧ (x0_i < (4 : Int))) →
  (h9 : x0_pos = ((x0_end + (1 : Int)) + x0_i)) →
  (h10 : x0_ref = ($mod.sf_digit x0_hash x0_i)) →
  $goal"
reject="$vars
$none
$length
$valid
  (h8 : x0_valid = false) →
  $goal"
accept="$vars
  (h1 : x0_out = (some x0_pair)) →
  (h2 : x0_pair = ({ f_start := x0_start, f_end := x0_end } : $ty)) →
  (h3 : x0_start = ((Makoto.Seq.len x0_tag) + (1 : Int))) →
  (h4 : x0_start < x0_end) →
$length
$hash
$valid
  (h8 : x0_valid = true) →
  (h9 : x0_size = (Makoto.Seq.len x0_tag)) →
  (h10 : x0_i = (4 : Int)) →
  (h11 : ∀ b1_m : Int, (((0 : Int) ≤ b1_m) ∧ (b1_m < x0_size)) → ((Makoto.Seq.get x0_data b1_m) = (Makoto.Seq.get x0_tag b1_m))) →
  (h12 : ∀ b2_n : Int, (((0 : Int) ≤ b2_n) ∧ (b2_n < x0_i)) → ((Makoto.Seq.get x0_data ((x0_end + (1 : Int)) + b2_n)) = ($mod.sf_digit x0_hash b2_n))) →
  (h13 : x0_byte = (Makoto.Seq.get x0_data x0_size)) →
  (h14 : x0_bad = (decide (x0_byte ≠ (58 : Int)))) →
  (h15 : (x0_bad = false) → (x0_j = x0_end)) →
  (h16 : (x0_bad = false) → (x0_ref = (Makoto.Seq.get x0_data x0_j))) →
  (h17 : (x0_bad = false) → (x0_flag = (decide (x0_ref ≠ (35 : Int))))) →
  (h18 : x0_bad = false) →
  (h19 : x0_flag = false) →
  $goal"
claim 0 mismatch "$tag"
claim 0 wrong_digit "$digit"
claim 0 rejection "$reject"
claim 0 region "$accept"
bad() {
    changed=$(printf '%s\n' "$3" | sed "$2")
    [ "$changed" != "$3" ] || exit 1
    claim 3 "$1" "$changed"
}
bad past_tag '/(h8 /s/< /≤ /' "$tag"
bad different_index '/(h9 /s/x0_pos/x0_i/' "$tag"
bad no_error '/(h3 /s/true/false/' "$tag"
bad past_digit '/(h8 /s/4 :/5 :/' "$digit"
bad wrong_input '/(h6 /s/x0_data/x0_tag/' "$digit"
bad off_by_one '/(h9 /s/1 :/2 :/' "$digit"
bad wrong_order '/(h10 /s/x0_i/x0_j/' "$digit"
bad altered_digit '/(h10 /s/sf_digit/sf_alt/' "$digit"
bad wrong_end '/(h5 /s/(5 :/(4 :/' "$reject"
bad different_predicate '/(h7 /s/sf_valid/sf_alt/' "$reject"
bad one_direction '/(h7 /s/↔/→/' "$reject"
bad no_failure '/(h8 /s/false/true/' "$reject"
bad missing_length '/(h9 /d' "$accept"
bad missing_digit '/(h10 /s/4 :/3 :/' "$accept"
bad missing_read '/(h16 /d' "$accept"
bad different_guard '/(h16 /s/false/true/' "$accept"
bad missing_marker '/(h19 /d' "$accept"
bad start_offset '/(h3 /s/1 :/2 :/' "$accept"
bad empty_body '/(h4 /s/</≤/' "$accept"
bad wrong_data '/(h11 /s/x0_tag/x0_data/' "$accept"
bad wrong_predicate '/(h7 /s/sf_valid/sf_alt/' "$accept"
bad short_range '/(h12 /s/b2_n < x0_i/b2_n < x0_j/' "$accept"
bad quantified_capture 's/b2_n/x0_i/g' "$accept"
bad record_capture 's/b0_r/x0_pair/g' "$accept"
bad opposite_branch 's/none => (¬/none => (/' "$accept"
bad changed_marker '/(h17 /s/35 :/36 :/' "$accept"
bad_model() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$3"
    defs=$base
}
bad_model payload_shape 's/f_end : Int/f_stop : Int/' "$accept"
bad_model other_marker 's/58 :/59 :/' "$accept"
bad_model other_length 's/4 :/3 :/' "$digit"
bad_model other_tag 's/= x0_tag))/= x0_candidate))/' "$tag"
bad_model binder_capture 's/b1_i/x0_tag/g' "$accept"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Literal parsing controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = e33b601023ca0722c6841fc644471275cf2121c92662a6801eeab8cc9c9568fa ]
    grep -q '^total 2804 .* marked 4 open 143$' "$tmp/out"
    echo 'Matched the ordered list of 143 open Norito statements.'
fi
