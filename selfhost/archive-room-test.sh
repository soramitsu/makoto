#!/bin/sh
# Check failed validation, tags, span sizes and layout-dependent capacity.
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
    "$derive" archive-coverage-v68 "$1" "$2" >"$tmp/out" || code=$?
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
    elif [ "$2" = joined ]; then
        # The arithmetic profile also handles these shorter expressions.
        grep -q '^total 1 .* open 0$' "$tmp/out"
    else
        # Shorter instances may also close using earlier arithmetic rules.
        grep -q '^total 1 .* open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

inductive m_test.T_Layout where
  | v_Short | v_Long | v_Packed
deriving DecidableEq
instance : Inhabited MakotoPkg.m_test.T_Layout := ⟨MakotoPkg.m_test.T_Layout.v_Short⟩

structure m_test.T_Record where
  f_data : List Int
  f_len : Int
deriving DecidableEq

def m_test.sf_valid (x0_s : List Int) (x0_a : Int) (x0_n : Int) : Prop :=
  x0_a = x0_n

def m_test.sf_width (x0_n : Int) : Int :=
  if g0 : x0_n ≥ (0 : Int) then (if c1 : x0_n < (128 : Int) then (1 : Int) else ((1 : Int) + (MakotoPkg.m_test.sf_width (x0_n / (128 : Int))))) else (0 : Int)
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_test.sf_required (x0_small : Bool) (x0_n : Int) : Int :=
  x0_n + (if x0_small = true then (MakotoPkg.m_test.sf_width x0_n) else (8 : Int))

end MakotoPkg
'
defs=$base
vars='∀ (x0_s : List Int) (x0_o : List Int) (x0_n : Int) (x0_width : Int) (x0_pos : Int) (x0_ok : Bool) (x0_dec : Bool) (x0_small : Bool) (x0_out : Option Int) (x0_mode : MakotoPkg.m_test.T_Layout) (x0_copy : MakotoPkg.m_test.T_Layout) (x0_r : MakotoPkg.m_test.T_Record) (x0_end : Int),'
width='MakotoPkg.m_test.sf_width'
size='MakotoPkg.m_test.sf_required'
fixed='MakotoPkg.m_test.T_Layout.v_Long'
prefix="$vars
  (h1 : x0_out = (none : Option Int)) →"
failure='match x0_out with | some b1_i => (x0_pos < b1_i) | none => ((x0_o = x0_o) ∧'
reject="$prefix
  (h2 : x0_n = (Makoto.Seq.len x0_s)) →
  (h3 : (x0_ok = true) ↔ (MakotoPkg.m_test.sf_valid x0_s (0 : Int) x0_n)) →
  (h4 : x0_ok = false) →
  $failure ((¬(MakotoPkg.m_test.sf_valid x0_s (0 : Int) (Makoto.Seq.len x0_s))) ∨ (x0_pos > (Makoto.Seq.len x0_o))))"
claim 0 invalid "$reject"
claim 3 wrong_validity "$(printf '%s' "$reject" | sed '/(h4 :/s/false/true/')"
claim 3 missing_link "$(printf '%s' "$reject" | sed '/(h2 :/d')"
claim 3 wrong_sequence "$(printf '%s' "$reject" | sed '/(h3 :/s/x0_s/x0_o/')"
single="$prefix
  (h2 : x0_pos ≥ (Makoto.Seq.len x0_o)) →
  (h3 : (0 : Int) ≤ (Makoto.Seq.len x0_s)) →
  $failure (((x0_pos + (1 : Int)) + ($size x0_small (Makoto.Seq.len x0_s))) > (Makoto.Seq.len x0_o)))"
claim 0 tag "$single"
claim 3 tag_missing_guard "$(printf '%s' "$single" | sed '/(h2 :/d')"
claim 3 wrong_absence "$(printf '%s' "$single" | sed '/(h1 :/d')"
claim 3 different_output "$(printf '%s' "$single" | sed 's/(x0_o = x0_o)/(x0_o = x0_s)/')"
span="$prefix
  (h2 : x0_n = (Makoto.Seq.len x0_s)) →
  (h3 : x0_width = (if x0_small = true then ($width x0_n) else (8 : Int))) →
  (h4 : ((x0_pos + x0_width) + x0_n) > (Makoto.Seq.len x0_o)) →
  $failure ((x0_pos + ($size x0_small (Makoto.Seq.len x0_s))) > (Makoto.Seq.len x0_o)))"
claim 0 span "$span"
claim 3 no_length "$(printf '%s' "$span" | sed '/(h2 :/d')"
claim 3 covered "$(printf '%s' "$span" | sed '/(h4 :/s/>/≥/')"
claim 3 wrong_flag "$(printf '%s' "$span" | sed '/(h3 :/s/x0_small/x0_dec/')"
claim 3 wrong_width "$(printf '%s' "$span" | sed '/(h3 :/s/8 : Int/9 : Int/')"
record="$prefix
  (h2 : x0_n = x0_r.f_len) →
  (h3 : x0_width = (if x0_mode = $fixed then (8 : Int) else ($width x0_n))) →
  (h4 : ((x0_pos + x0_width) + x0_n) > (Makoto.Seq.len x0_o)) →
  $failure ((x0_r.f_len > (Makoto.Seq.len x0_r.f_data)) ∨ (((x0_pos + (if x0_mode = $fixed then (8 : Int) else ($width x0_r.f_len))) + x0_r.f_len) > (Makoto.Seq.len x0_o))))"
claim 0 record "$record"
claim 3 other_record_width "$(printf '%s' "$record" | sed '/(h3 :/s/v_Long/v_Short/')"
claim 3 stale_length "$(printf '%s' "$record" | sed '/(h2 :/d')"
claim 3 no_record_bound "$(printf '%s' "$record" | sed '/(h4 :/d')"
reserve="$prefix
  (h2 : x0_copy = $fixed) →
  (h3 : x0_dec = (decide (x0_mode = x0_copy))) →
  (h4 : (x0_dec = true) → (x0_n = ((x0_end - x0_pos) - (8 : Int)))) →
  (h5 : (x0_dec = false) → (x0_n = ((x0_end - x0_pos) - (1 : Int)))) →
  (h6 : x0_small = (decide (x0_mode ≠ x0_copy))) →
  (h7 : x0_width = (if x0_small = true then ($width x0_n) else (8 : Int))) →
  (h8 : ((x0_pos + x0_width) + x0_n) > (Makoto.Seq.len x0_o)) →
  $failure (((x0_end > (Makoto.Seq.len x0_o)) ∨ ((x0_pos + (if x0_mode = $fixed then (8 : Int) else (1 : Int))) > x0_end)) ∨ ((x0_pos + ($size (Makoto.toBool (x0_mode ≠ $fixed)) ((x0_end - x0_pos) - (if x0_mode = $fixed then (8 : Int) else (1 : Int))))) > (Makoto.Seq.len x0_o))))"
claim 0 reserve "$reserve"
claim 3 lost_short "$(printf '%s' "$reserve" | sed '/(h5 :/d')"
claim 3 wrong_reserved "$(printf '%s' "$reserve" | sed '/(h4 :/s/8 : Int/1 : Int/')"
claim 3 wrong_polarity "$(printf '%s' "$reserve" | sed '/(h6 :/s/≠/=/')"
defs=$(printf '%s' "$base" | sed 's/else (0 : Int)/else (-1 : Int)/')
defs="$defs
"
claim 3 changed_counter "$single"
defs=$(printf '%s' "$base" | sed 's/) else (8 : Int)/) else (1 : Int)/')
defs="$defs
"
claim 3 changed_model "$span"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Failed writer controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 1f8859b202abc40e516cc885561fffb7c349490c11cdfe3a05ef330e191e9fb2 ]
    grep -q '^total 2804 .* room 5 open 207$' "$tmp/out"
    echo 'Matched the ordered list of 207 open Norito statements.'
fi
