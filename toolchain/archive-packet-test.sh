#!/bin/sh
# Check eight-byte and canonical seven-bit writes with an exact frame.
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
    "$derive" archive-coverage-v71 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* packet 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

def m_wire.sf_capacity (x0_radix : Int) (x0_n : Int) : Int :=
  if g0 : (x0_radix > (0 : Int)) ∧ (x0_n ≥ (0 : Int)) then (if c1 : x0_n = (0 : Int) then (1 : Int) else (x0_radix * (MakotoPkg.m_wire.sf_capacity x0_radix (x0_n - (1 : Int))))) else (0 : Int)
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_wire.sf_groups (x0_value : Int) : Int :=
  if g0 : x0_value ≥ (0 : Int) then (if c1 : x0_value < (128 : Int) then (1 : Int) else ((1 : Int) + (MakotoPkg.m_wire.sf_groups (x0_value / (128 : Int))))) else (0 : Int)
termination_by (x0_value + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_wire.sf_digits (x0_data : List Int) (x0_at : Int) (x0_n : Int) (x0_radix : Int) (x0_marker : Int) (x0_value : Int) : Prop :=
  @dite Prop ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((x0_radix > (0 : Int)) ∧ (x0_n ≥ (0 : Int))) ∧ ((0 : Int) ≤ x0_at)) ∧ ((x0_at + x0_n) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then True else (if c2 : (Makoto.Seq.get x0_data x0_at) = (x0_marker + (x0_value % x0_radix)) then (MakotoPkg.m_wire.sf_digits x0_data (x0_at + (1 : Int)) (x0_n - (1 : Int)) x0_radix x0_marker (x0_value / x0_radix)) else False)) (fun g0 => False)
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_wire.sf_var_bytes (x0_data : List Int) (x0_at : Int) (x0_value : Int) : Prop :=
  @dite Prop ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ (x0_value ≥ (0 : Int))) (Classical.propDecidable _) (fun g0 => @dite Prop (let b0_chain : Int := (0 : Int); let b1_chain : Int := x0_at; let b2_chain : Int := Makoto.Seq.len x0_data; if c2 : b0_chain ≤ b1_chain then (b1_chain < b2_chain) else False) (Classical.propDecidable _) (fun c1 => if c3 : x0_value < (128 : Int) then ((Makoto.Seq.get x0_data x0_at) = x0_value) else (if c4 : (Makoto.Seq.get x0_data x0_at) = ((128 : Int) + (x0_value % (128 : Int))) then (MakotoPkg.m_wire.sf_var_bytes x0_data (x0_at + (1 : Int)) (x0_value / (128 : Int))) else False)) (fun c1 => False)) (fun g0 => False)
termination_by (x0_value + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_wire.sf_wrote (x0_before : List Int) (x0_after : List Int) (x0_at : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_at) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

def m_wire.sf_le_value (x0_arr : List Int) (x0_at : Int) (x0_width : Int) : Int :=
  x0_at + x0_width

def m_wire.sf_prefix (x0_data : List Int) (x0_at : Int) (x0_next : Int) (x0_compact : Bool) (x0_value : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at < x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_data)))) ∧ (x0_value ≥ (0 : Int))) ∧ (((x0_compact = true) → ((x0_next = (x0_at + (MakotoPkg.m_wire.sf_groups x0_value))) ∧ (MakotoPkg.m_wire.sf_var_bytes x0_data x0_at x0_value))) ∧ ((¬(x0_compact = true)) → ((x0_next = (x0_at + (8 : Int))) ∧ ((MakotoPkg.m_wire.sf_le_value x0_data x0_at (8 : Int)) = x0_value))))

end MakotoPkg
'
defs=$base
m='MakotoPkg.m_wire'
vars='∀ (x0_buf : List Int) (x0_tmp : List Int) (x0_out : List Int) (x0_at : Int) (x0_flag : Bool) (x0_val : Int) (x0_q : Int) (x0_pos : Int) (x0_end : Int) (x0_opt : Option Int),'
width="(if x0_flag = true then ($m.sf_groups x0_val) else (8 : Int))"
prefix="$vars
  (h1 : x0_opt = (some x0_end)) →
  (h2 : x0_val ≥ (0 : Int)) →"
goal="match x0_opt with | some b2_i => ((($m.sf_wrote x0_buf x0_out x0_at b2_i) ∧ (b2_i = (x0_at + $width))) ∧ ($m.sf_prefix x0_out x0_at b2_i x0_flag x0_val)) | none => ((x0_out = x0_buf) ∧ ((x0_at + $width) > (Makoto.Seq.len x0_out)))"
fixed="$prefix
  (h3 : x0_flag = false) →
  (h4 : x0_out = x0_tmp) →
  (h5 : $m.sf_wrote x0_buf x0_tmp x0_at (x0_at + (8 : Int))) →
  (h6 : ($m.sf_le_value x0_tmp x0_at (8 : Int)) = x0_val) →
  (h7 : x0_end = (x0_at + (8 : Int))) →
  $goal"
claim 0 fixed "$fixed"
claim 3 wrong_mode "$(printf '%s' "$fixed" | sed '/(h3 :/s/false/true/')"
claim 3 no_result "$(printf '%s' "$fixed" | sed '/(h1 :/d')"
claim 3 no_alias "$(printf '%s' "$fixed" | sed '/(h4 :/d')"
claim 3 dropped_frame "$(printf '%s' "$fixed" | sed '/(h5 :/d')"
claim 3 wrong_start "$(printf '%s' "$fixed" | sed '/(h5 :/s/x0_at/x0_pos/')"
claim 3 wrong_read "$(printf '%s' "$fixed" | sed '/(h6 :/s/x0_val/x0_q/')"
claim 3 short_write "$(printf '%s' "$fixed" | sed '/(h7 :/s/8 : Int/7 : Int/')"
compact="$prefix
  (h3 : x0_flag = true) →
  (h4 : x0_out = (Makoto.Seq.update x0_tmp x0_pos x0_q)) →
  (h5 : $m.sf_wrote x0_buf x0_tmp x0_at x0_pos) →
  (h6 : $m.sf_digits x0_tmp x0_at (x0_pos - x0_at) (128 : Int) (128 : Int) x0_val) →
  (h7 : x0_end = (x0_pos + (1 : Int))) →
  (h8 : x0_q = (x0_val / ($m.sf_capacity (128 : Int) (x0_pos - x0_at)))) →
  (h9 : x0_pos < (Makoto.Seq.len x0_tmp)) →
  (h10 : ((0 : Int) ≤ x0_q) ∧ (x0_q < (128 : Int))) →
  (h11 : (x0_pos > x0_at) → (x0_q > (0 : Int))) →
  $goal"
claim 0 compact "$compact"
claim 3 wrong_slot "$(printf '%s' "$compact" | sed '/(h4 :/s/x0_pos/x0_at/')"
claim 3 wrong_quotient "$(printf '%s' "$compact" | sed '/(h4 :/s/x0_q/x0_val/')"
claim 3 wrong_marker "$(printf '%s' "$compact" | sed '/(h6 :/s/128 : Int) x0_val/0 : Int) x0_val/')"
claim 3 changed_radix "$(printf '%s' "$compact" | sed '/(h8 :/s/128/256/')"
claim 3 no_capacity "$(printf '%s' "$compact" | sed '/(h9 :/s/</≤/')"
claim 3 not_last "$(printf '%s' "$compact" | sed '/(h10 :/s/</≤/')"
claim 3 overlong "$(printf '%s' "$compact" | sed '/(h11 :/d')"
claim 3 changed_goal "$(printf '%s' "$compact" | sed '/^  match /s/x0_at +/x0_at -/')"
claim 3 negative_value "$(printf '%s' "$compact" | sed '/(h2 :/d')"
for rule in count digits bytes model quotient; do
    case $rule in
        count) edit='/if g0 : x0_value ≥/s/128/129/' ;;
        digits) edit='/if c2 : (Makoto.Seq.get/s/x0_marker +/x0_marker -/' ;;
        bytes) edit='/b0_chain/s/b1_chain < b2_chain/b1_chain > b2_chain/' ;;
        model) edit='/x0_compact = true/s/x0_compact = true/x0_compact = false/' ;;
        quotient) edit='/if g0 : (x0_radix/s/x0_radix \*/x0_radix +/' ;;
    esac
    defs=$(printf '%s' "$base" | sed "$edit")
    defs="$defs
"
    [ "$defs" != "$base" ]
    claim 3 "changed_$rule" "$compact"
done
defs=$base
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Prefix writers controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = b4707ed43186522659c667a5f29ad75aae2c7801109d84feb07265dd67fc7086 ]
    grep -q '^total 2804 .* packet 2 open 198$' "$tmp/out"
    echo 'Matched the ordered list of 198 open Norito statements.'
fi
