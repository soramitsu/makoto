#!/bin/sh
# Check the bounded header fields and both branches of the public wrapper.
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
    "$derive" archive-coverage-v76 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* inspected 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

inductive m_codec.T_Tag where
  | v_Fixed | v_Compact | v_Dense
deriving DecidableEq
instance : Inhabited MakotoPkg.m_codec.T_Tag := ⟨MakotoPkg.m_codec.T_Tag.v_Fixed⟩

structure m_codec.T_Header where
  f_layout : MakotoPkg.m_codec.T_Tag
  f_size : Int
  f_checksum : Int
deriving DecidableEq

def m_codec.sf_word (x0_data : List Int) (x0_at : Int) (x0_count : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ (((0 : Int) ≤ x0_count) ∧ (x0_count ≤ (8 : Int)))) ∧ ((x0_at + x0_count) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_count = (0 : Int) then (0 : Int) else (let b3_last : Int := x0_count - (1 : Int); Makoto.bor (64 : Nat) false (MakotoPkg.m_codec.sf_word x0_data x0_at b3_last) (((Makoto.Seq.get x0_data (x0_at + b3_last)) * (Makoto.pow2 (b3_last * (8 : Int)))) % (18446744073709551616 : Int)))) (fun g0 => (0 : Int))
termination_by (x0_count + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_codec.sf_magic (x0_data : List Int) : Prop :=
  ((((((Makoto.Seq.len x0_data) ≥ (40 : Int)) ∧ ((Makoto.Seq.get x0_data (0 : Int)) = (78 : Int))) ∧ ((Makoto.Seq.get x0_data (1 : Int)) = (82 : Int))) ∧ ((Makoto.Seq.get x0_data (2 : Int)) = (84 : Int))) ∧ ((Makoto.Seq.get x0_data (3 : Int)) = (48 : Int))) ∧ ((Makoto.Seq.get x0_data (4 : Int)) = (0 : Int))

def m_codec.sf_bounded_metadata (x0_data : List Int) (x0_schema : List Int) (x0_maximum : Int) : Prop :=
  (((((((Makoto.Seq.len x0_data) ≥ (40 : Int)) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ (MakotoPkg.m_codec.sf_magic x0_data)) ∧ ((Makoto.Seq.get x0_data (22 : Int)) = (0 : Int))) ∧ ((((Makoto.Seq.get x0_data (5 : Int)) = (0 : Int)) ∧ (((Makoto.Seq.get x0_data (39 : Int)) = (0 : Int)) ∨ ((Makoto.Seq.get x0_data (39 : Int)) = (2 : Int)))) ∨ (((Makoto.Seq.get x0_data (5 : Int)) = (1 : Int)) ∧ ((Makoto.Seq.get x0_data (39 : Int)) = (0 : Int))))) ∧ (∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < (16 : Int))) → ((Makoto.Seq.get x0_data ((6 : Int) + b0_i)) = (Makoto.Seq.get x0_schema b0_i)))) ∧ ((MakotoPkg.m_codec.sf_word x0_data (23 : Int) (8 : Int)) ≤ x0_maximum)

def m_codec.sf_metadata (x0_data : List Int) (x0_schema : List Int) : Prop :=
  MakotoPkg.m_codec.sf_bounded_metadata x0_data x0_schema (67108864 : Int)

def m_codec.sf_declared (x0_data : List Int) : MakotoPkg.m_codec.T_Tag :=
  if (Makoto.Seq.get x0_data (5 : Int)) = (1 : Int) then MakotoPkg.m_codec.T_Tag.v_Dense else (if (Makoto.Seq.get x0_data (39 : Int)) = (2 : Int) then MakotoPkg.m_codec.T_Tag.v_Compact else MakotoPkg.m_codec.T_Tag.v_Fixed)

end MakotoPkg
'
defs=$base
mod='MakotoPkg.m_codec'
ty="$mod.T_Header"
max='(67108864 : Int)'
vars="∀ (x0_s : List Int) (x0_key : List Int) (x0_max : Int) (x0_n : Int) (x0_i : Int) (x0_j : Int) (x0_p : Int) (x0_q : Int) (x0_result : Option $ty) (x0_prev : Option $ty),"
tag="(b0_h.f_layout = ($mod.sf_declared x0_s))"
size="(b0_h.f_size = ($mod.sf_word x0_s (23 : Int) (8 : Int)))"
sum="(b0_h.f_checksum = ($mod.sf_word x0_s (31 : Int) (8 : Int)))"
bound="($mod.sf_bounded_metadata x0_s x0_key x0_max)"
goal="match x0_result with | some b0_h => (((($bound ∧ (b0_h.f_size ≤ x0_max)) ∧ $tag) ∧ $size) ∧ $sum) | none => (¬$bound)"
mismatch="$vars
  (h1 : x0_result = (none : Option $ty)) →
  (h2 : ((0 : Int) ≤ x0_i) ∧ (x0_i < (16 : Int))) →
  (h3 : x0_j = ((6 : Int) + x0_i)) →
  (h4 : x0_p = (Makoto.Seq.get x0_s x0_j)) →
  (h5 : x0_q = (Makoto.Seq.get x0_key x0_i)) →
  (h6 : x0_p ≠ x0_q) →
  $goal"
claim 0 mismatch "$mismatch"
claim 3 wrong_comparison "$(printf '%s' "$mismatch" | sed '/(h6 :/s/≠/=/')"
claim 3 no_origin "$(printf '%s' "$mismatch" | sed '/(h3 :/d')"
claim 3 off_by_one "$(printf '%s' "$mismatch" | sed '/(h3 :/s/6 : Int/7 : Int/')"
claim 3 last_offset "$(printf '%s' "$mismatch" | sed '/(h2 :/s/</≤/')"
claim 3 wrong_key "$(printf '%s' "$mismatch" | sed '/(h5 :/s/x0_key/x0_s/')"
claim 3 no_result "$(printf '%s' "$mismatch" | sed '/(h1 :/d')"
old=$(printf '%s' "$goal" | sed "s/x0_max/$max/g; s/x0_result/x0_prev/")
meta="($mod.sf_metadata x0_s x0_key)"
schema='(∀ b3_i : Int, (((0 : Int) ≤ b3_i) ∧ (b3_i < (16 : Int))) → ((Makoto.Seq.get x0_s ((6 : Int) + b3_i)) = (Makoto.Seq.get x0_key b3_i)))'
reads='(((Makoto.Seq.len x0_s) ≥ (40 : Int)) ∧ ((Makoto.Seq.len x0_key) = (16 : Int)))'
reads="($reads ∧ (b0_h.f_size ≤ $max))"
for pair in 0-78 1-82 2-84 3-48 4-0 22-0;do
    at=$(echo "$pair" | cut -d- -f1)
    value=$(echo "$pair" | cut -d- -f2)
    reads="($reads ∧ ((Makoto.Seq.get x0_s ($at : Int)) = ($value : Int)))"
done
wrapper="$vars
  (h1 : $old) →
  (h2 : x0_result = x0_prev) →
  match x0_result with | some b0_h => ((((($reads ∧ $schema) ∧ $meta) ∧ $tag) ∧ $size) ∧ $sum) | none => (¬$meta)"
claim 0 wrapper "$wrapper"
claim 3 other_limit "$(printf '%s' "$wrapper" | sed '/(h1 :/s/67108864/67108865/g')"
claim 3 other_checksum "$(printf '%s' "$wrapper" | sed '/(h1 :/s/31 : Int/30 : Int/')"
claim 3 different_result "$(printf '%s' "$wrapper" | sed '/(h2 :/d')"
claim 3 different_magic "$(printf '%s' "$wrapper" | sed '/^  match /s/78 : Int/77 : Int/')"
claim 3 different_schema "$(printf '%s' "$wrapper" | sed '/^  match /s/6 : Int) + b3/7 : Int) + b3/')"
vars="∀ (x0_s : List Int) (x0_key : List Int) (x0_max : Int) (x0_count : Int) (x0_go : Bool) (x0_tag : $mod.T_Tag) (x0_size : Int) (x0_sum : Int) (x0_obj : $ty) (x0_result : Option $ty)"
obs='  (h1 : (Makoto.Seq.len x0_s) ≥ (40 : Int)) →
  (h2 : (Makoto.Seq.len x0_key) = (16 : Int)) →
  (h3 : x0_go = false) →'
for pair in 0-78 1-82 2-84 3-48 4-0 22-0 5-0 39-0;do
    at=$(echo "$pair" | cut -d- -f1)
    value=$(echo "$pair" | cut -d- -f2)
    idx=x1_i$at
    byte=x1_b$at
    vars="$vars ($idx : Int) ($byte : Int)"
    if [ "$at" = 2 ]; then
        obs="$obs
  (h1$at : (x0_go = false) → ($idx = ($at : Int))) →
  (h2$at : (x0_go = false) → ($byte = (Makoto.Seq.get x0_s $idx))) →"
    else
        obs="$obs
  (h1$at : $idx = ($at : Int)) →
  (h2$at : $byte = (Makoto.Seq.get x0_s $idx)) →"
    fi
    obs="$obs
  (h3$at : $byte = ($value : Int)) →"
done
success="$vars,
$obs
  (h401 : x0_tag = $mod.T_Tag.v_Fixed) →
  (h402 : x0_count = (16 : Int)) →
  (h403 : ∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < x0_count)) → ((Makoto.Seq.get x0_s ((6 : Int) + b4_i)) = (Makoto.Seq.get x0_key b4_i))) →
  (h404 : x0_size = ($mod.sf_word x0_s (23 : Int) (8 : Int))) →
  (h405 : x0_sum = ($mod.sf_word x0_s (31 : Int) (8 : Int))) →
  (h406 : x0_size ≤ x0_max) →
  (h407 : x0_obj = ({ f_layout := x0_tag, f_size := x0_size, f_checksum := x0_sum } : $ty)) →
  (h408 : x0_result = (some x0_obj)) →
  $goal"
claim 0 success "$success"
claim 3 wrong_guard "$(printf '%s' "$success" | sed '/(h3 :/s/false/true/')"
claim 3 missing_guard "$(printf '%s' "$success" | sed '/(h3 :/d')"
claim 3 changed_index "$(printf '%s' "$success" | sed '/(h12 :/s/2 : Int/3 : Int/')"
claim 3 wrong_layout "$(printf '%s' "$success" | sed '/(h401 :/s/v_Fixed/v_Dense/')"
claim 3 partial_loop "$(printf '%s' "$success" | sed '/(h402 :/s/16 : Int/15 : Int/')"
claim 3 moved_schema "$(printf '%s' "$success" | sed '/(h403 :/s/6 : Int/7 : Int/')"
claim 3 changed_size "$(printf '%s' "$success" | sed '/(h404 :/s/23 : Int/24 : Int/')"
claim 3 absent_bound "$(printf '%s' "$success" | sed '/(h406 :/d')"
claim 3 changed_record "$(printf '%s' "$success" | sed '/(h407 :/s/f_checksum := x0_sum/f_checksum := x0_size/')"
defs=$(printf '%s' "$base" | sed '/78 : Int/s/78 : Int/77 : Int/')
defs="$defs
"
[ "$defs" != "$base" ]
claim 3 magic_declaration "$wrapper"
claim 3 different_check "$success"
defs=$(printf '%s' "$base" | sed '/b0_i : Int/s/6 : Int) +/7 : Int) +/')
defs="$defs
"
[ "$defs" != "$base" ]
claim 3 schema_declaration "$mismatch"
defs=$base
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Header inspection controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 512f9885509bdc4e5f1b92c71dd3e7b686fe69f2e2d531ba4610316f07b60108 ]
    grep -q '^total 2804 .* inspected 3 open 181$' "$tmp/out"
    echo 'Matched the ordered list of 181 open Norito statements.'
fi
