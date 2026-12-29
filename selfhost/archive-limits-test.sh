#!/bin/sh
# Check signed, positive and wide failure arms, their unchanged outputs and a retry.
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
    "$derive" archive-coverage-v82 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* limits 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

structure m_code.T_Number where
  f_value : Int
  f_next : Int
deriving DecidableEq

structure m_code.T_Twin where
  f_low : Int
  f_high : Int
  f_next : Int
deriving DecidableEq

def m_code.sf_wrote (x0_before : List Int) (x0_after : List Int) (x0_at : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_at) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

def m_code.sf_word_width (x0_width : Int) : Prop :=
  (((x0_width = (1 : Int)) ∨ (x0_width = (2 : Int))) ∨ (x0_width = (4 : Int))) ∨ (x0_width = (8 : Int))

def m_code.sf_capacity (x0_radix : Int) (x0_n : Int) : Int :=
  if g0 : (x0_radix > (0 : Int)) ∧ (x0_n ≥ (0 : Int)) then (if c1 : x0_n = (0 : Int) then (1 : Int) else (x0_radix * (MakotoPkg.m_code.sf_capacity x0_radix (x0_n - (1 : Int))))) else (0 : Int)
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_code.sf_le_value (x0_data : List Int) (x0_at : Int) (x0_width : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_width)) ∧ ((x0_at + x0_width) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_width = (0 : Int) then (0 : Int) else ((Makoto.Seq.get x0_data x0_at) + ((256 : Int) * (MakotoPkg.m_code.sf_le_value x0_data (x0_at + (1 : Int)) (x0_width - (1 : Int)))))) (fun g0 => (0 : Int))
termination_by (x0_width + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_code.sf_signed_word (x0_bits : Int) (x0_width : Int) : Int :=
  if x0_bits < (if x0_width = (1 : Int) then (128 : Int) else (if x0_width = (2 : Int) then (32768 : Int) else (if x0_width = (4 : Int) then (2147483648 : Int) else (9223372036854775808 : Int)))) then x0_bits else (x0_bits - ((2 : Int) * (if x0_width = (1 : Int) then (128 : Int) else (if x0_width = (2 : Int) then (32768 : Int) else (if x0_width = (4 : Int) then (2147483648 : Int) else (9223372036854775808 : Int))))))

end MakotoPkg
'
defs=$base
overflow='∀ (x0_in : List Int) (cw1_0 : List Int) (cw2_0 : List Int) (cr1 : Option Int) (cr2 : Option Int),
  (h1 : match cr1 with | some b1_n => (((((MakotoPkg.m_code.sf_wrote x0_in cw1_0 (0 : Int) b1_n) ∧ (MakotoPkg.m_code.sf_word_width (2 : Int))) ∧ (b1_n = ((0 : Int) + (2 : Int)))) ∧ ((MakotoPkg.m_code.sf_le_value cw1_0 (0 : Int) (2 : Int)) = (65536 : Int))) ∧ ((65536 : Int) < (MakotoPkg.m_code.sf_capacity (256 : Int) (2 : Int)))) | none => ((cw1_0 = x0_in) ∧ (((¬(MakotoPkg.m_code.sf_word_width (2 : Int))) ∨ (((0 : Int) + (2 : Int)) > (Makoto.Seq.len cw1_0))) ∨ ((65536 : Int) ≥ (MakotoPkg.m_code.sf_capacity (256 : Int) (2 : Int)))))) →
  (h2 : match cr2 with | some b1_n => ((((MakotoPkg.m_code.sf_wrote cw1_0 cw2_0 (1 : Int) b1_n) ∧ (b1_n = ((1 : Int) + (16 : Int)))) ∧ ((MakotoPkg.m_code.sf_le_value cw2_0 (1 : Int) (8 : Int)) = (0 : Int))) ∧ ((MakotoPkg.m_code.sf_le_value cw2_0 ((1 : Int) + (8 : Int)) (8 : Int)) = (0 : Int))) | none => ((cw2_0 = cw1_0) ∧ (((1 : Int) + (16 : Int)) > (Makoto.Seq.len cw2_0)))) →
  (h3 : (Makoto.Seq.len cw2_0) = (16 : Int)) →
  ((cr1 = (none : Option Int)) ∧ (cr2 = (none : Option Int))) ∧ (x0_in = cw2_0)'
claim 0 overflow "$overflow"
unsupported='∀ (x0_in : List Int) (cr3 : Option MakotoPkg.m_code.T_Number) (cr4 : Option MakotoPkg.m_code.T_Twin),
  (h1 : match cr3 with | some b2_v => ((((((((1 : Int) ≤ b2_v.f_next) ∧ (b2_v.f_next ≤ (9 : Int))) ∧ ((9 : Int) ≤ (Makoto.Seq.len x0_in))) ∧ (MakotoPkg.m_code.sf_word_width (3 : Int))) ∧ (b2_v.f_next = ((1 : Int) + (3 : Int)))) ∧ (b2_v.f_value = (MakotoPkg.m_code.sf_le_value x0_in (1 : Int) (3 : Int)))) ∧ (b2_v.f_value < (MakotoPkg.m_code.sf_capacity (256 : Int) (3 : Int)))) | none => (((¬(MakotoPkg.m_code.sf_word_width (3 : Int))) ∨ ((9 : Int) > (Makoto.Seq.len x0_in))) ∨ (((1 : Int) + (3 : Int)) > (9 : Int)))) →
  (h2 : match cr4 with | some b2_v => (((((((1 : Int) ≤ b2_v.f_next) ∧ (b2_v.f_next ≤ (16 : Int))) ∧ ((16 : Int) ≤ (Makoto.Seq.len x0_in))) ∧ (b2_v.f_next = ((1 : Int) + (16 : Int)))) ∧ (b2_v.f_low = (MakotoPkg.m_code.sf_le_value x0_in (1 : Int) (8 : Int)))) ∧ (b2_v.f_high = (MakotoPkg.m_code.sf_le_value x0_in ((1 : Int) + (8 : Int)) (8 : Int)))) | none => (((16 : Int) > (Makoto.Seq.len x0_in)) ∨ (((1 : Int) + (16 : Int)) > (16 : Int)))) →
  (cr3 = (none : Option MakotoPkg.m_code.T_Number)) ∧ (cr4 = (none : Option MakotoPkg.m_code.T_Twin))'
claim 0 unsupported "$unsupported"
signed='∀ (x0_in : List Int) (cw5_0 : List Int) (cw6_0 : List Int) (cw7_0 : List Int) (cr5 : Option Int) (cr6 : Option Int) (cr7 : Option Int),
  (h1 : match cr5 with | some b1_n => ((((MakotoPkg.m_code.sf_wrote x0_in cw5_0 (0 : Int) b1_n) ∧ (MakotoPkg.m_code.sf_word_width (1 : Int))) ∧ (b1_n = ((0 : Int) + (1 : Int)))) ∧ ((MakotoPkg.m_code.sf_signed_word (MakotoPkg.m_code.sf_le_value cw5_0 (0 : Int) (1 : Int)) (1 : Int)) = (128 : Int))) | none => ((cw5_0 = x0_in) ∧ ((((¬(MakotoPkg.m_code.sf_word_width (1 : Int))) ∨ (((0 : Int) + (1 : Int)) > (Makoto.Seq.len cw5_0))) ∨ (((2 : Int) * (128 : Int)) < ((0 : Int) - (MakotoPkg.m_code.sf_capacity (256 : Int) (1 : Int))))) ∨ (((2 : Int) * (128 : Int)) ≥ (MakotoPkg.m_code.sf_capacity (256 : Int) (1 : Int)))))) →
  (h2 : match cr6 with | some b1_n => ((((MakotoPkg.m_code.sf_wrote cw5_0 cw6_0 (1 : Int) b1_n) ∧ (MakotoPkg.m_code.sf_word_width (2 : Int))) ∧ (b1_n = ((1 : Int) + (2 : Int)))) ∧ ((MakotoPkg.m_code.sf_signed_word (MakotoPkg.m_code.sf_le_value cw6_0 (1 : Int) (2 : Int)) (2 : Int)) = (-32769 : Int))) | none => ((cw6_0 = cw5_0) ∧ ((((¬(MakotoPkg.m_code.sf_word_width (2 : Int))) ∨ (((1 : Int) + (2 : Int)) > (Makoto.Seq.len cw6_0))) ∨ (((2 : Int) * (-32769 : Int)) < ((0 : Int) - (MakotoPkg.m_code.sf_capacity (256 : Int) (2 : Int))))) ∨ (((2 : Int) * (-32769 : Int)) ≥ (MakotoPkg.m_code.sf_capacity (256 : Int) (2 : Int)))))) →
  (h3 : match cr7 with | some b1_n => ((((((MakotoPkg.m_code.sf_wrote cw6_0 cw7_0 (0 : Int) b1_n) ∧ (MakotoPkg.m_code.sf_word_width (2 : Int))) ∧ ((2 : Int) > (1 : Int))) ∧ (b1_n = ((0 : Int) + (2 : Int)))) ∧ ((0 : Int) > (0 : Int))) ∧ ((MakotoPkg.m_code.sf_le_value cw7_0 (0 : Int) (2 : Int)) = (0 : Int))) | none => ((cw7_0 = cw6_0) ∧ (((((¬(MakotoPkg.m_code.sf_word_width (2 : Int))) ∨ ((2 : Int) = (1 : Int))) ∨ ((0 : Int) = (0 : Int))) ∨ ((0 : Int) ≥ (MakotoPkg.m_code.sf_capacity (256 : Int) (2 : Int)))) ∨ (((0 : Int) + (2 : Int)) > (Makoto.Seq.len cw7_0))))) →
  (h4 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw5_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw5_0 w0)) ∧ ((Makoto.Seq.get cw5_0 w0) ≤ (255 : Int))))) →
  (h5 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw6_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw6_0 w0)) ∧ ((Makoto.Seq.get cw6_0 w0) ≤ (255 : Int))))) →
  (((cr5 = (none : Option Int)) ∧ (cr6 = (none : Option Int))) ∧ (cr7 = (none : Option Int))) ∧ (cw7_0 = x0_in)'
claim 0 signed "$signed"
retry='∀ (x0_in : List Int) (cw8_0 : List Int) (x0_saved : List Int) (x0_read : List Int) (cw10_0 : List Int) (cr8 : Option Int) (cr9 : Option MakotoPkg.m_code.T_Number) (cr10 : Option Int) (cr11 : Option MakotoPkg.m_code.T_Number),
  (h1 : match cr8 with | some b1_n => ((((MakotoPkg.m_code.sf_wrote x0_in cw8_0 (1 : Int) b1_n) ∧ (MakotoPkg.m_code.sf_word_width (8 : Int))) ∧ (b1_n = ((1 : Int) + (8 : Int)))) ∧ ((MakotoPkg.m_code.sf_signed_word (MakotoPkg.m_code.sf_le_value cw8_0 (1 : Int) (8 : Int)) (8 : Int)) = (-9223372036854775808 : Int))) | none => ((cw8_0 = x0_in) ∧ ((((¬(MakotoPkg.m_code.sf_word_width (8 : Int))) ∨ (((1 : Int) + (8 : Int)) > (Makoto.Seq.len cw8_0))) ∨ (((2 : Int) * (-9223372036854775808 : Int)) < ((0 : Int) - (MakotoPkg.m_code.sf_capacity (256 : Int) (8 : Int))))) ∨ (((2 : Int) * (-9223372036854775808 : Int)) ≥ (MakotoPkg.m_code.sf_capacity (256 : Int) (8 : Int)))))) →
  (h2 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw8_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw8_0 w0)) ∧ ((Makoto.Seq.get cw8_0 w0) ≤ (255 : Int))))) →
  (h3 : (Makoto.Seq.len cw8_0) = (9 : Int)) →
  (h4 : x0_saved = cw8_0) →
  (h5 : x0_read = x0_saved) →
  (h6 : match cr9 with | some b2_v => ((((((((1 : Int) ≤ b2_v.f_next) ∧ ((b2_v.f_next ≤ (3 : Int)) ∧ ((3 : Int) ≤ (Makoto.Seq.len x0_read)))) ∧ (MakotoPkg.m_code.sf_word_width (2 : Int))) ∧ ((2 : Int) > (1 : Int))) ∧ (b2_v.f_next = ((1 : Int) + (2 : Int)))) ∧ (b2_v.f_value > (0 : Int))) ∧ (b2_v.f_value = (MakotoPkg.m_code.sf_le_value x0_read (1 : Int) (2 : Int)))) | none => (((((¬(MakotoPkg.m_code.sf_word_width (2 : Int))) ∨ ((2 : Int) = (1 : Int))) ∨ ((3 : Int) > (Makoto.Seq.len x0_read))) ∨ (((1 : Int) + (2 : Int)) > (3 : Int))) ∨ ((MakotoPkg.m_code.sf_le_value x0_read (1 : Int) (2 : Int)) = (0 : Int)))) →
  (h7 : match cr10 with | some b1_n => ((((((MakotoPkg.m_code.sf_wrote x0_read cw10_0 (1 : Int) b1_n) ∧ (MakotoPkg.m_code.sf_word_width (2 : Int))) ∧ ((2 : Int) > (1 : Int))) ∧ (b1_n = ((1 : Int) + (2 : Int)))) ∧ ((9 : Int) > (0 : Int))) ∧ ((MakotoPkg.m_code.sf_le_value cw10_0 (1 : Int) (2 : Int)) = (9 : Int))) | none => ((cw10_0 = x0_read) ∧ (((((¬(MakotoPkg.m_code.sf_word_width (2 : Int))) ∨ ((2 : Int) = (1 : Int))) ∨ ((9 : Int) = (0 : Int))) ∨ ((9 : Int) ≥ (MakotoPkg.m_code.sf_capacity (256 : Int) (2 : Int)))) ∨ (((1 : Int) + (2 : Int)) > (Makoto.Seq.len cw10_0))))) →
  (h8 : (Makoto.Seq.len cw10_0) = (9 : Int)) →
  (h9 : match cr11 with | some b2_v => ((((((((1 : Int) ≤ b2_v.f_next) ∧ ((b2_v.f_next ≤ (3 : Int)) ∧ ((3 : Int) ≤ (Makoto.Seq.len cw10_0)))) ∧ (MakotoPkg.m_code.sf_word_width (2 : Int))) ∧ ((2 : Int) > (1 : Int))) ∧ (b2_v.f_next = ((1 : Int) + (2 : Int)))) ∧ (b2_v.f_value > (0 : Int))) ∧ (b2_v.f_value = (MakotoPkg.m_code.sf_le_value cw10_0 (1 : Int) (2 : Int)))) | none => (((((¬(MakotoPkg.m_code.sf_word_width (2 : Int))) ∨ ((2 : Int) = (1 : Int))) ∨ ((3 : Int) > (Makoto.Seq.len cw10_0))) ∨ (((1 : Int) + (2 : Int)) > (3 : Int))) ∨ ((MakotoPkg.m_code.sf_le_value cw10_0 (1 : Int) (2 : Int)) = (0 : Int)))) →
  ((cr9 = (none : Option MakotoPkg.m_code.T_Number)) ∧ (cr10 = (some (3 : Int)))) ∧ (cr11 = (some ({ f_value := (9 : Int), f_next := (3 : Int) } : MakotoPkg.m_code.T_Number)))'
claim 0 retry "$retry"
reject() {
    mutated=$(printf '%s' "$2" | sed "$3")
    [ "$mutated" != "$2" ] || exit 1
    claim 3 "$1" "$mutated"
}
reject within_limit "$overflow" '/(h1 :/s/65536/65535/g'
reject wide_fits "$overflow" '/(h3 :/s/16 : Int/17 : Int/'
reject no_extent "$overflow" '/(h3 :/d'
reject missing_alias "$overflow" '/(h2 :/s/cw1_0/x0_in/g'
reject no_data "$overflow" '/(h1 :/s/cw1_0 = x0_in/cw1_0 = cw1_0/'
reject stale_result "$overflow" '/cr1 = (none /s/x0_in/cw1_0/'
reject changed_width "$unsupported" '/(h1 :/s/3 : Int/4 : Int/g'
reject valid_extent "$unsupported" '/(h2 :/s/1 : Int/0 : Int/g'
reject wrong_result "$unsupported" '/cr3 = (none /s/T_Twin/T_Number/'
reject alias_capture "$unsupported" '/(h2 :/s/b2_v/x0_in/g'
reject signed_limit "$signed" '/(h1 :/s/128 : Int/127 : Int/g'
reject signed_minimum "$signed" '/(h2 :/s/-32769/-32768/g'
reject nonzero "$signed" '/(h3 :/s/((0 : Int) > (0 : Int))/((1 : Int) > (0 : Int))/'
reject inconsistent_prior "$signed" '/(h3 :/s/cw6_0/cw5_0/g'
reject altered_bound "$signed" '/(h4 :/s/255 : Int/256 : Int/g'
reject disjoined "$signed" '/cr5 = (none /s/∧/∨/'
reject first_digit "$retry" '/(h1 :/s/5808 : Int/5807 : Int/g'
reject outside_power "$retry" '/(h1 :/s/5808 : Int/5809 : Int/g'
reject missing_origin "$retry" '/(h4 :/d'
reject disconnected "$retry" '/(h5 :/d'
reject short_initial "$retry" '/(h3 :/s/9 : Int/8 : Int/'
reject different_offset "$retry" '/(h6 :/s/(1 : Int) +/(0 : Int) +/g'
reject changed_decoder "$retry" '/(h6 :/s/sf_le_value/sf_other/g'
reject missing_nonzero "$retry" '/(h6 :/s/ > (0 : Int)/ ≥ (0 : Int)/'
reject zero_retry "$retry" '/(h7 :/s/9 : Int/0 : Int/g'
reject retry_short "$retry" '/(h8 :/s/9 : Int/2 : Int/'
reject earlier_value "$retry" '/(h9 :/s/cw10_0/x0_read/g'
reject different_observation "$retry" '/f_value :=/s/9 : Int/8 : Int/'
bad_model() {
    defs=$(printf '%s' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$3"
    defs=$base
}
bad_model wrong_width '/x0_width = (1 : Int)/s/2 : Int/3 : Int/g' "$unsupported"
bad_model extra_field 's/f_high : Int/f_other : Int/' "$unsupported"
bad_model altered_power '/x0_radix \*/s/ \* / + /' "$overflow"
bad_model weakened_effect '/x0_before/s/x0_next)/x0_at)/' "$overflow"
bad_model sign_bias '/if x0_bits/s/32768/32769/g' "$signed"
bad_model altered_base '/@dite/s/256 : Int/257 : Int/' "$retry"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Word limit controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 1506a56c66016ac78f8f46849c89e44ca861fc00eda742bb6c87bc9222a105bc ]
    grep -q '^total 2804 .* limits 4 open 154$' "$tmp/out"
    echo 'Matched the ordered list of 154 open Norito statements.'
fi
