#!/bin/sh
# Check header writes, layout selection, schema and byte domains.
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
    "$derive" archive-coverage-v90 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* framing 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

inductive m_core.T_Layout where
  | v_Fixed | v_Compact | v_Dense
deriving DecidableEq

def m_core.sf_word (x0_data : List Int) (x0_at : Int) (x0_count : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ (((0 : Int) ≤ x0_count) ∧ (x0_count ≤ (8 : Int)))) ∧ ((x0_at + x0_count) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_count = (0 : Int) then (0 : Int) else (let b3_last : Int := x0_count - (1 : Int); Makoto.bor (64 : Nat) false (MakotoPkg.m_core.sf_word x0_data x0_at b3_last) (((Makoto.Seq.get x0_data (x0_at + b3_last)) * (Makoto.pow2 (b3_last * (8 : Int)))) % (18446744073709551616 : Int)))) (fun g0 => (0 : Int))
termination_by (x0_count + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_core.sf_magic (x0_data : List Int) : Prop :=
  ((((((Makoto.Seq.len x0_data) ≥ (40 : Int)) ∧ ((Makoto.Seq.get x0_data (0 : Int)) = (78 : Int))) ∧ ((Makoto.Seq.get x0_data (1 : Int)) = (82 : Int))) ∧ ((Makoto.Seq.get x0_data (2 : Int)) = (84 : Int))) ∧ ((Makoto.Seq.get x0_data (3 : Int)) = (48 : Int))) ∧ ((Makoto.Seq.get x0_data (4 : Int)) = (0 : Int))

def m_core.sf_declared (x0_data : List Int) : MakotoPkg.m_core.T_Layout :=
  if (Makoto.Seq.get x0_data (5 : Int)) = (1 : Int) then MakotoPkg.m_core.T_Layout.v_Dense else (if (Makoto.Seq.get x0_data (39 : Int)) = (2 : Int) then MakotoPkg.m_core.T_Layout.v_Compact else MakotoPkg.m_core.T_Layout.v_Fixed)

def m_core.sf_bounded_metadata (x0_data : List Int) (x0_schema : List Int) (x0_maximum : Int) : Prop :=
  (((((((Makoto.Seq.len x0_data) ≥ (40 : Int)) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ (MakotoPkg.m_core.sf_magic x0_data)) ∧ ((Makoto.Seq.get x0_data (22 : Int)) = (0 : Int))) ∧ ((((Makoto.Seq.get x0_data (5 : Int)) = (0 : Int)) ∧ (((Makoto.Seq.get x0_data (39 : Int)) = (0 : Int)) ∨ ((Makoto.Seq.get x0_data (39 : Int)) = (2 : Int)))) ∨ (((Makoto.Seq.get x0_data (5 : Int)) = (1 : Int)) ∧ ((Makoto.Seq.get x0_data (39 : Int)) = (0 : Int))))) ∧ (∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < (16 : Int))) → ((Makoto.Seq.get x0_data ((6 : Int) + b0_i)) = (Makoto.Seq.get x0_schema b0_i)))) ∧ ((MakotoPkg.m_core.sf_word x0_data (23 : Int) (8 : Int)) ≤ x0_maximum)

def m_core.sf_metadata (x0_data : List Int) (x0_schema : List Int) : Prop :=
  MakotoPkg.m_core.sf_bounded_metadata x0_data x0_schema (67108864 : Int)

def m_core.sf_wrote (x0_before : List Int) (x0_after : List Int) (x0_at : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_at) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

end MakotoPkg
'
defs=$base
mod=MakotoPkg.m_core
ty="$mod.T_Layout"
frame="∀ (x0_prefix : List Int) (x0_schema : List Int) (x0_filled : List Int) (x0_layout : $ty) (x0_before : List Int) (x0_after : List Int) (x0_written : List Int) (x0_at : Int) (x0_i : Int) (x0_count : Int) (x0_n : Int) (x0_end : Int) (x0_branch : $ty) (x0_ok : Bool) (x0_yes : Int) (x0_no : Int) (x0_flag : Int),
  (h1 : ($mod.sf_magic x0_prefix) ∧ ((Makoto.Seq.get x0_prefix (5 : Int)) = (if x0_layout = $ty.v_Dense then (1 : Int) else (0 : Int)))) →
  (h2 : (Makoto.Seq.len x0_schema) = (16 : Int)) →
  (h3 : x0_i = (16 : Int)) →
  (h4 : x0_n ≤ (67108864 : Int)) →
  (h5 : ∀ b3_i : Int, (((0 : Int) ≤ b3_i) ∧ (b3_i < x0_i)) → ((Makoto.Seq.get x0_prefix ((6 : Int) + b3_i)) = (Makoto.Seq.get x0_schema b3_i))) →
  (h6 : x0_at = (22 : Int)) →
  (h7 : x0_filled = (Makoto.Seq.update x0_prefix x0_at (0 : Int))) →
  (h8 : $mod.sf_wrote x0_filled x0_written (23 : Int) ((23 : Int) + (8 : Int))) →
  (h9 : x0_count = x0_n) →
  (h10 : ($mod.sf_word x0_written (23 : Int) (8 : Int)) = x0_count) →
  (h11 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_written)) → (((0 : Int) ≤ (Makoto.Seq.get x0_written w0)) ∧ ((Makoto.Seq.get x0_written w0) ≤ (255 : Int))))) →
  (h12 : x0_before = x0_written) →
  (h13 : x0_end = (39 : Int)) →
  (h14 : x0_branch = $ty.v_Compact) →
  (h15 : x0_ok = (decide (x0_layout = x0_branch))) →
  (h16 : (x0_ok = true) → (x0_yes = (2 : Int))) →
  (h17 : (x0_ok = false) → (x0_no = (0 : Int))) →
  (h18 : (x0_ok = true) → (x0_flag = x0_yes)) →
  (h19 : (x0_ok = false) → (x0_flag = x0_no)) →
  (h20 : x0_after = (Makoto.Seq.update x0_before x0_end x0_flag)) →
  (h21 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_after)) → (((0 : Int) ≤ (Makoto.Seq.get x0_after w0)) ∧ ((Makoto.Seq.get x0_after w0) ≤ (255 : Int))))) →
  (($mod.sf_metadata x0_after x0_schema) ∧ (($mod.sf_declared x0_after) = x0_layout)) ∧ (($mod.sf_word x0_after (23 : Int) (8 : Int)) = x0_n)"
claim 0 frame "$frame"
mutate() {
    changed=$(printf '%s\n' "$frame" | sed "$2")
    [ "$changed" != "$frame" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate magic '/(h1 /s/sf_magic/sf_other/'
mutate mode '/(h1 /s/v_Dense/v_Compact/'
mutate schema '/(h2 /s/16 :/15 :/'
mutate incomplete '/(h3 /s/16 :/15 :/'
mutate length '/(h4 /d'
mutate shifted '/(h5 /s/6 :/7 :/'
mutate bound '/(h5 /s/b3_i/x0_i/g'
mutate prefix '/(h6 /s/22 :/21 :/'
mutate older '/(h8 /s/x0_filled/x0_prefix/'
mutate word '/(h10 /s/23 :/22 :/'
mutate count '/(h9 /d'
mutate prior '/(h11 /d'
mutate current '/(h21 /d'
mutate last '/(h13 /s/39 :/30 :/'
mutate branch '/(h14 /s/v_Compact/v_Dense/'
mutate compact '/(h16 /s/2 :/1 :/'
mutate reversed '/(h19 /s/false/true/'
mutate write '/(h20 /s/x0_flag/x0_no/'
bad_model() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$frame"
    defs=$base
}
bad_model fourth_variant 's/| v_Dense$/| v_Dense | v_Other/'
bad_model another_layout 's/v_Dense else/v_Fixed else/'
bad_model wrong_metadata 's/67108864 : Int/67108863 : Int/'
bad_model wrong_magic 's/78 : Int/79 : Int/'
bad_model wrong_reader 's/64 : Nat/32 : Nat/'
bad_model wrong_writes 's/≥ x0_next/> x0_next/'
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Header assembly controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 6816b220b9820b08263c69a0dc914e826a099af8bcd5509c26a4539d5b6230d9 ]
    grep -q '^total 2804 .* framing 1 open 132$' "$tmp/out"
    echo 'Matched the ordered list of 132 open Norito statements.'
fi
