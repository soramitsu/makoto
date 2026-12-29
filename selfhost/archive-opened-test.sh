#!/bin/sh
# Check header absence, extent, padding, checksum, and successful field binding.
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
    "$derive" archive-coverage-v75 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* opened 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

inductive m_test.T_Kind where
  | v_Short | v_Long
deriving DecidableEq
instance : Inhabited MakotoPkg.m_test.T_Kind := ⟨MakotoPkg.m_test.T_Kind.v_Short⟩

structure m_test.T_Meta where
  f_layout : MakotoPkg.m_test.T_Kind
  f_size : Int
  f_checksum : Int
deriving DecidableEq

structure m_test.T_View where
  f_start : Int
  f_layout : MakotoPkg.m_test.T_Kind
deriving DecidableEq

def m_test.sf_metadata (x0_data : List Int) (x0_schema : List Int) : Prop :=
  (Makoto.Seq.len x0_schema) = (16 : Int)

def m_test.sf_declared (x0_data : List Int) : MakotoPkg.m_test.T_Kind :=
  MakotoPkg.m_test.T_Kind.v_Long

def m_test.sf_offset (x0_layout : MakotoPkg.m_test.T_Kind) (x0_alignment : Int) : Int :=
  x0_alignment

def m_test.sf_word (x0_data : List Int) (x0_pos : Int) (x0_n : Int) : Int :=
  Makoto.Seq.get x0_data x0_pos

def m_test.sf_checksum (x0_data : List Int) (x0_a : Int) (x0_b : Int) : Int :=
  Makoto.Seq.get x0_data (0 : Int)

def m_test.sf_padded (x0_data : List Int) (x0_start : Int) : Prop :=
  (((40 : Int) ≤ x0_start) ∧ (x0_start ≤ (Makoto.Seq.len x0_data))) ∧ (∀ b3_i : Int, (((40 : Int) ≤ b3_i) ∧ (b3_i < x0_start)) → ((Makoto.Seq.get x0_data b3_i) = (0 : Int)))

def m_test.sf_valid (x0_data : List Int) (x0_used : Int) (x0_schema : List Int) (x0_alignment : Int) : Prop :=
  ((((x0_used < (40 : Int)) ∨ (x0_used > (Makoto.Seq.len x0_data))) ∨ (¬(MakotoPkg.m_test.sf_metadata x0_data x0_schema))) → False) ∧ ((¬(((x0_used < (40 : Int)) ∨ (x0_used > (Makoto.Seq.len x0_data))) ∨ (¬(MakotoPkg.m_test.sf_metadata x0_data x0_schema)))) → ((((((40 : Int) ≤ (MakotoPkg.m_test.sf_offset (MakotoPkg.m_test.sf_declared x0_data) x0_alignment)) ∧ ((MakotoPkg.m_test.sf_offset (MakotoPkg.m_test.sf_declared x0_data) x0_alignment) ≤ x0_used)) ∧ ((MakotoPkg.m_test.sf_word x0_data (23 : Int) (8 : Int)) = (x0_used - (MakotoPkg.m_test.sf_offset (MakotoPkg.m_test.sf_declared x0_data) x0_alignment)))) ∧ (MakotoPkg.m_test.sf_padded x0_data (MakotoPkg.m_test.sf_offset (MakotoPkg.m_test.sf_declared x0_data) x0_alignment))) ∧ ((MakotoPkg.m_test.sf_word x0_data (31 : Int) (8 : Int)) = (MakotoPkg.m_test.sf_checksum x0_data (MakotoPkg.m_test.sf_offset (MakotoPkg.m_test.sf_declared x0_data) x0_alignment) x0_used))))

end MakotoPkg
'
defs=$base
mod='MakotoPkg.m_test'
vars="∀ (x0_in : List Int) (x0_key : List Int) (x0_n : Int) (x0_a : Int) (x0_h : $mod.T_Meta) (x0_tmp : $mod.T_Meta) (x0_head : $mod.T_Meta) (x0_call : Option $mod.T_Meta) (x0_copy : Option $mod.T_Meta) (x0_tag : $mod.T_Kind) (x0_pos : Int) (x0_start : Int) (x0_i : Int) (x0_value : Int) (x0_obj : $mod.T_View) (x0_ret : Option $mod.T_View),"
meta="($mod.sf_metadata x0_in x0_key)"
header="(((((((Makoto.Seq.len x0_key) = (16 : Int)) ∧ (b0_h.f_size ≤ (67108864 : Int))) ∧ $meta) ∧ (b0_h.f_layout = ($mod.sf_declared x0_in))) ∧ (b0_h.f_size = ($mod.sf_word x0_in (23 : Int) (8 : Int)))) ∧ (b0_h.f_checksum = ($mod.sf_word x0_in (31 : Int) (8 : Int))))"
prefix="$vars
  (h1 : match x0_call with | some b0_h => $header | none => (¬$meta)) →
  (h2 : x0_copy = x0_call) →"
reject="(h20 : x0_ret = (none : Option $mod.T_View)) →"
valid="($mod.sf_valid x0_in x0_n x0_key x0_a)"
goal="match x0_ret with | some b2_f => (((((((((40 : Int) ≤ b2_f.f_start) ∧ (b2_f.f_start ≤ x0_n)) ∧ (x0_n ≤ (Makoto.Seq.len x0_in))) ∧ ((Makoto.Seq.len x0_key) = (16 : Int))) ∧ ((x0_n - b2_f.f_start) ≤ (67108864 : Int))) ∧ $valid) ∧ (b2_f.f_layout = ($mod.sf_declared x0_in))) ∧ (b2_f.f_start = ($mod.sf_offset b2_f.f_layout x0_a))) | none => (¬$valid)"
empty="$prefix
  (h3 : (Option.isSome x0_copy) = false) →
  $reject
  $goal"
claim 0 missing "$empty"
claim 3 wrong_arm "$(printf '%s' "$empty" | sed '/(h3 :/s/false/true/')"
claim 3 wrong_identity "$(printf '%s' "$empty" | sed '/(h2 :/d')"
claim 3 different_input "$(printf '%s' "$empty" | sed '/(h1 :/s/none => (¬(MakotoPkg.m_test.sf_metadata x0_in/none => (¬(MakotoPkg.m_test.sf_metadata x0_key/')"
present="$prefix
  (h3 : (Option.isSome x0_copy) = true) →
  (h4 : ((Option.isSome x0_copy) = true) → (x0_copy = (some x0_h))) →
  (h5 : ((Option.isSome x0_copy) = true) → (x0_tmp = x0_h)) →
  (h6 : x0_head = x0_tmp) →
  (h7 : x0_tag = x0_head.f_layout) →
  (h8 : x0_pos = ($mod.sf_offset x0_tag x0_a)) →
  (h9 : x0_start = x0_pos) →"
outside="$present
  (h10 : x0_start > x0_n) →
  $reject
  $goal"
claim 0 outside "$outside"
claim 3 equality "$(printf '%s' "$outside" | sed '/(h10 :/s/>/≥/')"
claim 3 wrong_layout "$(printf '%s' "$outside" | sed '/(h7 :/d')"
claim 3 wrong_alignment "$(printf '%s' "$outside" | sed '/(h8 :/s/x0_a/x0_i/')"
claim 3 length_only "$(printf '%s' "$outside" | sed '/(h8 :/s/x0_pos/(Makoto.Seq.len x0_in)/')"
padding="$present
  (h10 : ((40 : Int) ≤ x0_i) ∧ (x0_i < x0_start)) →
  (h11 : x0_value = (Makoto.Seq.get x0_in x0_i)) →
  (h12 : x0_value ≠ (0 : Int)) →
  $reject
  $goal"
claim 0 padding "$padding"
claim 3 before_padding "$(printf '%s' "$padding" | sed '/(h10 :/s/40/39/')"
claim 3 after_padding "$(printf '%s' "$padding" | sed '/(h10 :/s/</≤/')"
claim 3 zero_padding "$(printf '%s' "$padding" | sed '/(h12 :/s/≠/=/')"
control="(h10 : x0_value = ($mod.sf_checksum x0_in x0_start x0_n)) →"
bad="$present
  $control
  (h11 : x0_value ≠ x0_head.f_checksum) →
  $reject
  $goal"
claim 0 check "$bad"
claim 3 correct_value "$(printf '%s' "$bad" | sed '/(h11 :/s/≠/=/')"
claim 3 changed_field "$(printf '%s' "$bad" | sed '/(h11 :/s/f_checksum/f_size/')"
claim 3 missing_header "$(printf '%s' "$bad" | sed '/(h4 :/d')"
claim 3 changed_guard "$(printf '%s' "$bad" | sed '/(h5 :/s/true/false/')"
accept="$present
  $control
  (h11 : x0_value = x0_head.f_checksum) →
  (h12 : (((40 : Int) ≤ x0_start) ∧ (x0_start ≤ x0_n)) ∧ (x0_n ≤ (Makoto.Seq.len x0_in))) →
  (h13 : x0_head.f_size = (x0_n - x0_start)) →
  (h14 : $mod.sf_padded x0_in x0_i) →
  (h15 : x0_start = x0_i) →
  (h16 : x0_obj = ({ f_start := x0_start, f_layout := x0_tag } : $mod.T_View)) →
  (h17 : x0_ret = (some x0_obj)) →
  $goal"
claim 0 complete "$accept"
claim 3 wrong_sum "$(printf '%s' "$accept" | sed '/(h11 :/s/ = / ≠ /')"
claim 3 weak_bound "$(printf '%s' "$accept" | sed '/(h1 :/s/67108864/67108865/')"
claim 3 missing_length "$(printf '%s' "$accept" | sed '/(h13 :/d')"
claim 3 missing_padding "$(printf '%s' "$accept" | sed '/(h14 :/d')"
claim 3 partial_padding "$(printf '%s' "$accept" | sed '/(h15 :/s/= /≥ /')"
claim 3 wrong_record "$(printf '%s' "$accept" | sed '/(h16 :/s/f_start := x0_start/f_start := x0_n/')"
claim 3 wrong_target "$(printf '%s' "$accept" | sed '/^  match /s/40 : Int/41 : Int/')"
claim 3 hidden_positive "$(printf '%s' "$accept" | sed '/(h1 :/s/∧/∨/')"
defs=$(printf '%s' "$base" | sed '/b3_i : Int/s/40/41/g')
defs="$defs
"
[ "$defs" != "$base" ]
claim 3 changed_padding "$padding"
defs=$(printf '%s' "$base" | sed '/→ False/s/31 : Int/32 : Int/')
defs="$defs
"
[ "$defs" != "$base" ]
claim 3 changed_offset "$accept"
claim 3 changed_failure "$bad"
defs=$base
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Frame opening controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 6c0ac6288f49d536e96b605dee67163a31a0cefd800496c676872ce414a1d37b ]
    grep -q '^total 2804 .* opened 5 open 184$' "$tmp/out"
    echo 'Matched the ordered list of 184 open Norito statements.'
fi
