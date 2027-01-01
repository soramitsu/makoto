#!/bin/sh
# Check the ordinary byte flag, scalar validity and out-of-domain rejection.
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
    "$derive" archive-coverage-v95 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* characters 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

structure m_scalar.T_Symbol where
  f_value : Int
  f_next : Int
deriving DecidableEq

def m_scalar.sf_le_value (x0_data : List Int) (x0_at : Int) (x0_width : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_width)) ∧ ((x0_at + x0_width) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_width = (0 : Int) then (0 : Int) else ((Makoto.Seq.get x0_data x0_at) + ((256 : Int) * (MakotoPkg.m_scalar.sf_le_value x0_data (x0_at + (1 : Int)) (x0_width - (1 : Int)))))) (fun g0 => (0 : Int))
termination_by (x0_width + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_scalar.sf_wrote (x0_before : List Int) (x0_after : List Int) (x0_at : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_at) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

end MakotoPkg
'
defs=$base
mod=MakotoPkg.m_scalar
word="$mod.T_Symbol"
vars="∀ (x0_source : List Int) (x0_flagged : List Int) (x0_output : List Int) (x0_a : List Int) (x0_b : List Int) (x0_flag : Option Int) (x0_char : Option Int) (x0_readflag : Option $word) (x0_readchar : Option $word) (x0_bad : List Int) (x0_invalid : List Int),"
good="$vars
  (h1 : x0_source = (List.replicate (8 : Nat) (0 : Int))) →
  (h5 : (Makoto.Seq.len x0_flagged) = (Makoto.Seq.len x0_source)) →
  (h6 : match x0_flag with | some b0_n => ((($mod.sf_wrote x0_source x0_flagged (0 : Int) b0_n) ∧ (b0_n = ((0 : Int) + (1 : Int)))) ∧ ((Makoto.Seq.get x0_flagged (0 : Int)) = (if true = true then (1 : Int) else (0 : Int)))) | none => ((x0_flagged = x0_source) ∧ ((0 : Int) ≥ (Makoto.Seq.len x0_flagged)))) →
  (h7 : x0_a = x0_flagged) →
  (h13 : (Makoto.Seq.len x0_output) = (Makoto.Seq.len x0_a)) →
  (h14 : match x0_char with | some b0_n => ((((($mod.sf_wrote x0_a x0_output (1 : Int) b0_n) ∧ (b0_n = ((1 : Int) + (4 : Int)))) ∧ ((65 : Int) ≤ (1114111 : Int))) ∧ (((65 : Int) < (55296 : Int)) ∨ ((65 : Int) > (57343 : Int)))) ∧ (($mod.sf_le_value x0_output (1 : Int) (4 : Int)) = (65 : Int))) | none => ((x0_output = x0_a) ∧ (((((1 : Int) + (4 : Int)) > (Makoto.Seq.len x0_output)) ∨ ((65 : Int) > (1114111 : Int))) ∨ (((55296 : Int) ≤ (65 : Int)) ∧ ((65 : Int) ≤ (57343 : Int)))))) →
  (h15 : x0_b = x0_output) →"
flag="$good
  (h20 : match x0_readflag with | some b0_w => (((((((0 : Int) ≤ b0_w.f_next) ∧ (b0_w.f_next ≤ (1 : Int))) ∧ ((1 : Int) ≤ (Makoto.Seq.len x0_b))) ∧ (b0_w.f_next = ((0 : Int) + (1 : Int)))) ∧ (b0_w.f_value = (Makoto.Seq.get x0_b (0 : Int)))) ∧ (b0_w.f_value ≤ (1 : Int))) | none => ((((1 : Int) > (Makoto.Seq.len x0_b)) ∨ ((0 : Int) ≥ (1 : Int))) ∨ ((Makoto.Seq.get x0_b (0 : Int)) > (1 : Int)))) →
  x0_readflag = (some ({ f_value := (1 : Int), f_next := (1 : Int) } : $word))"
letter="$good
  (h25 : match x0_readchar with | some b0_w => ((((((((1 : Int) ≤ b0_w.f_next) ∧ (b0_w.f_next ≤ (5 : Int))) ∧ ((5 : Int) ≤ (Makoto.Seq.len x0_b))) ∧ (b0_w.f_next = ((1 : Int) + (4 : Int)))) ∧ (b0_w.f_value = ($mod.sf_le_value x0_b (1 : Int) (4 : Int)))) ∧ (b0_w.f_value ≤ (1114111 : Int))) ∧ ((b0_w.f_value < (55296 : Int)) ∨ (b0_w.f_value > (57343 : Int)))) | none => (((((5 : Int) > (Makoto.Seq.len x0_b)) ∨ (((1 : Int) + (4 : Int)) > (5 : Int))) ∨ (($mod.sf_le_value x0_b (1 : Int) (4 : Int)) > (1114111 : Int))) ∨ (((55296 : Int) ≤ ($mod.sf_le_value x0_b (1 : Int) (4 : Int))) ∧ (($mod.sf_le_value x0_b (1 : Int) (4 : Int)) ≤ (57343 : Int))))) →
  x0_readchar = (some ({ f_value := (65 : Int), f_next := (5 : Int) } : $word))"
bad="$vars
  (h32 : x0_bad = ([(2 : Int)] : List Int)) →
  (h34 : x0_invalid = ([(0 : Int), (216 : Int), (0 : Int), (0 : Int)] : List Int)) →
  (h37 : match x0_readflag with | some b0_w => (((((((0 : Int) ≤ b0_w.f_next) ∧ (b0_w.f_next ≤ (1 : Int))) ∧ ((1 : Int) ≤ (Makoto.Seq.len x0_bad))) ∧ (b0_w.f_next = ((0 : Int) + (1 : Int)))) ∧ (b0_w.f_value = (Makoto.Seq.get x0_bad (0 : Int)))) ∧ (b0_w.f_value ≤ (1 : Int))) | none => ((((1 : Int) > (Makoto.Seq.len x0_bad)) ∨ ((0 : Int) ≥ (1 : Int))) ∨ ((Makoto.Seq.get x0_bad (0 : Int)) > (1 : Int)))) →
  (h42 : match x0_readchar with | some b0_w => ((((((((0 : Int) ≤ b0_w.f_next) ∧ (b0_w.f_next ≤ (4 : Int))) ∧ ((4 : Int) ≤ (Makoto.Seq.len x0_invalid))) ∧ (b0_w.f_next = ((0 : Int) + (4 : Int)))) ∧ (b0_w.f_value = ($mod.sf_le_value x0_invalid (0 : Int) (4 : Int)))) ∧ (b0_w.f_value ≤ (1114111 : Int))) ∧ ((b0_w.f_value < (55296 : Int)) ∨ (b0_w.f_value > (57343 : Int)))) | none => (((((4 : Int) > (Makoto.Seq.len x0_invalid)) ∨ (((0 : Int) + (4 : Int)) > (4 : Int))) ∨ (($mod.sf_le_value x0_invalid (0 : Int) (4 : Int)) > (1114111 : Int))) ∨ (((55296 : Int) ≤ ($mod.sf_le_value x0_invalid (0 : Int) (4 : Int))) ∧ (($mod.sf_le_value x0_invalid (0 : Int) (4 : Int)) ≤ (57343 : Int))))) →
  (h49 : match x0_char with | some b0_n => ((((($mod.sf_wrote x0_b x0_output (0 : Int) b0_n) ∧ (b0_n = ((0 : Int) + (4 : Int)))) ∧ ((1114112 : Int) ≤ (1114111 : Int))) ∧ (((1114112 : Int) < (55296 : Int)) ∨ ((1114112 : Int) > (57343 : Int)))) ∧ (($mod.sf_le_value x0_output (0 : Int) (4 : Int)) = (1114112 : Int))) | none => ((x0_output = x0_b) ∧ (((((0 : Int) + (4 : Int)) > (Makoto.Seq.len x0_output)) ∨ ((1114112 : Int) > (1114111 : Int))) ∨ (((55296 : Int) ≤ (1114112 : Int)) ∧ ((1114112 : Int) ≤ (57343 : Int)))))) →
  ((x0_readflag = (none : Option $word)) ∧ (x0_readchar = (none : Option $word))) ∧ (x0_char = (none : Option Int))"
claim 0 flag "$flag"
claim 0 letter "$letter"
claim 0 reject "$bad"
mutate() {
    changed=$(printf '%s\n' "$3" | sed "$2")
    [ "$changed" != "$3" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate no_flag '/(h6 /d' "$flag"
mutate no_extent '/(h5 /d' "$flag"
mutate overwritten '/(h14 /s/(1 :/(0 :/g' "$flag"
mutate wrong_flag '/(h6 /s/if true/if false/' "$flag"
mutate forced '/(h20 /s/≤ (1 : Int)/≤ (2 : Int)/' "$flag"
mutate no_alias '/(h15 /d' "$flag"
mutate wrong_value '/f_value :=/s/65 :/66 :/' "$letter"
mutate wrong_size '/f_value :=/s/5 : Int) }/4 : Int) }/' "$letter"
mutate wrong_limit '/(h25 /s/1114111/1114110/g' "$letter"
mutate changed_write '/(h14 /s/65 :/64 :/g' "$letter"
mutate changed_range '/(h25 /s/55296/55295/g' "$letter"
mutate exceeded '/(h1 /s/8 : Nat/4 : Nat/' "$letter"
mutate compatible '/(h32 /s/(2 :/(1 :/' "$bad"
mutate allowed '/(h34 /s/216 :/215 :/' "$bad"
mutate unknown '/(h34 /d' "$bad"
mutate old_limit '/(h49 /s/1114112/1114111/g' "$bad"
mutate selected '/(h37 /s/x0_bad/x0_invalid/g' "$bad"
mutate retyped '/(h42 /s/sf_le_value/sf_other/g' "$bad"
mutate capture 's/b0_w/x0_readflag/g' "$bad"
defs=$(printf '%s\n' "$base" | sed 's/≥ x0_next/> x0_next/')
defs="$defs
"
[ "$defs" != "$base" ] || exit 1
claim 3 different_effect "$flag"
defs=$(printf '%s\n' "$base" | sed 's/256 : Int/128 : Int/')
defs="$defs
"
[ "$defs" != "$base" ] || exit 1
claim 3 wrong_radix "$bad"
defs=$base
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Scalar characters controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = bfe27639b2b3e99459426b631c79b6027e1f754553d498f6dad50bbef7b18191 ]
    grep -q '^total 2804 .* characters 3 open 118$' "$tmp/out"
    echo 'Matched the ordered list of 118 open Norito statements.'
fi
