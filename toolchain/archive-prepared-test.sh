#!/bin/sh
# Compare complete prepared and direct frames including layout, payload, checksum and preserved suffix.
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
    "$derive" archive-coverage-v111 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* prepared 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

inductive m_coder.T_Layout where
  | v_Fixed | v_Compact | v_Dense
deriving DecidableEq

structure m_coder.T_View where
  f_start : Int
  f_layout : MakotoPkg.m_coder.T_Layout
deriving DecidableEq

def m_coder.sf_nibble (x0_word : Int) : Int :=
  Makoto.bxor (64 : Nat) false (x0_word / (16 : Int)) (Makoto.Seq.get ([(0 : Int), (9051005139383707209 : Int), (18102010278767414418 : Int), (9704381199536204507 : Int), (7257036000092981153 : Int), (1814259000023245288 : Int), (11493583972846619443 : Int), (16292555063049989498 : Int), (14514072000185962306 : Int), (13040162471224305931 : Int), (3628518000046490576 : Int), (5746791986423309721 : Int), (12527462061959317731 : Int), (15006518869663149738 : Int), (6263731030979658865 : Int), (3131865515489829432 : Int)] : List Int) (Makoto.band (64 : Nat) false x0_word (15 : Int)))

def m_coder.sf_step (x0_previous : Int) (x0_byte : Int) : Int :=
  (18446744073709551615 : Int) - (MakotoPkg.m_coder.sf_nibble (MakotoPkg.m_coder.sf_nibble (Makoto.bxor (64 : Nat) false ((18446744073709551615 : Int) - x0_previous) x0_byte)))

def m_coder.sf_checksum (x0_data : List Int) (x0_start : Int) (x0_end : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ (((0 : Int) ≤ x0_start) ∧ ((x0_start ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data))))) (Classical.propDecidable _) (fun g0 => if c1 : x0_end = x0_start then (0 : Int) else (MakotoPkg.m_coder.sf_step (MakotoPkg.m_coder.sf_checksum x0_data x0_start (x0_end - (1 : Int))) (Makoto.Seq.get x0_data (x0_end - (1 : Int))))) (fun g0 => (0 : Int))
termination_by ((x0_end - x0_start) + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_offset (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_alignment : Int) : Int :=
  if (x0_alignment = (0 : Int)) ∨ ((Makoto.band (64 : Nat) false x0_alignment ((x0_alignment - (1 : Int)) % (18446744073709551616 : Int))) ≠ (0 : Int)) then (0 : Int) else (if (x0_layout = MakotoPkg.m_coder.T_Layout.v_Dense) ∨ (x0_alignment ≤ (8 : Int)) then (40 : Int) else (if x0_alignment = (16 : Int) then (48 : Int) else (if x0_alignment = (32 : Int) then (64 : Int) else x0_alignment)))

def m_coder.sf_word (x0_data : List Int) (x0_at : Int) (x0_count : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ (((0 : Int) ≤ x0_count) ∧ (x0_count ≤ (8 : Int)))) ∧ ((x0_at + x0_count) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_count = (0 : Int) then (0 : Int) else (let b3_last : Int := x0_count - (1 : Int); Makoto.bor (64 : Nat) false (MakotoPkg.m_coder.sf_word x0_data x0_at b3_last) (((Makoto.Seq.get x0_data (x0_at + b3_last)) * (Makoto.pow2 (b3_last * (8 : Int)))) % (18446744073709551616 : Int)))) (fun g0 => (0 : Int))
termination_by (x0_count + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_magic (x0_data : List Int) : Prop :=
  ((((((Makoto.Seq.len x0_data) ≥ (40 : Int)) ∧ ((Makoto.Seq.get x0_data (0 : Int)) = (78 : Int))) ∧ ((Makoto.Seq.get x0_data (1 : Int)) = (82 : Int))) ∧ ((Makoto.Seq.get x0_data (2 : Int)) = (84 : Int))) ∧ ((Makoto.Seq.get x0_data (3 : Int)) = (48 : Int))) ∧ ((Makoto.Seq.get x0_data (4 : Int)) = (0 : Int))

def m_coder.sf_declared (x0_data : List Int) : MakotoPkg.m_coder.T_Layout :=
  if (Makoto.Seq.get x0_data (5 : Int)) = (1 : Int) then MakotoPkg.m_coder.T_Layout.v_Dense else (if (Makoto.Seq.get x0_data (39 : Int)) = (2 : Int) then MakotoPkg.m_coder.T_Layout.v_Compact else MakotoPkg.m_coder.T_Layout.v_Fixed)

def m_coder.sf_bounded_metadata (x0_data : List Int) (x0_schema : List Int) (x0_maximum : Int) : Prop :=
  (((((((Makoto.Seq.len x0_data) ≥ (40 : Int)) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ (MakotoPkg.m_coder.sf_magic x0_data)) ∧ ((Makoto.Seq.get x0_data (22 : Int)) = (0 : Int))) ∧ ((((Makoto.Seq.get x0_data (5 : Int)) = (0 : Int)) ∧ (((Makoto.Seq.get x0_data (39 : Int)) = (0 : Int)) ∨ ((Makoto.Seq.get x0_data (39 : Int)) = (2 : Int)))) ∨ (((Makoto.Seq.get x0_data (5 : Int)) = (1 : Int)) ∧ ((Makoto.Seq.get x0_data (39 : Int)) = (0 : Int))))) ∧ (∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < (16 : Int))) → ((Makoto.Seq.get x0_data ((6 : Int) + b0_i)) = (Makoto.Seq.get x0_schema b0_i)))) ∧ ((MakotoPkg.m_coder.sf_word x0_data (23 : Int) (8 : Int)) ≤ x0_maximum)

def m_coder.sf_metadata (x0_data : List Int) (x0_schema : List Int) : Prop :=
  MakotoPkg.m_coder.sf_bounded_metadata x0_data x0_schema (67108864 : Int)

def m_coder.sf_fits (x0_cap : Int) (x0_schema_len : Int) (x0_start : Int) (x0_used : Int) : Prop :=
  ((x0_schema_len = (16 : Int)) ∧ (((40 : Int) ≤ x0_start) ∧ ((x0_start ≤ x0_used) ∧ (x0_used ≤ x0_cap)))) ∧ ((x0_used - x0_start) ≤ (67108864 : Int))

def m_coder.sf_padded (x0_data : List Int) (x0_start : Int) : Prop :=
  (((40 : Int) ≤ x0_start) ∧ (x0_start ≤ (Makoto.Seq.len x0_data))) ∧ (∀ b3_i : Int, (((40 : Int) ≤ b3_i) ∧ (b3_i < x0_start)) → ((Makoto.Seq.get x0_data b3_i) = (0 : Int)))

def m_coder.sf_valid (x0_data : List Int) (x0_used : Int) (x0_schema : List Int) (x0_alignment : Int) : Prop :=
  ((((x0_used < (40 : Int)) ∨ (x0_used > (Makoto.Seq.len x0_data))) ∨ (¬(MakotoPkg.m_coder.sf_metadata x0_data x0_schema))) → False) ∧ ((¬(((x0_used < (40 : Int)) ∨ (x0_used > (Makoto.Seq.len x0_data))) ∨ (¬(MakotoPkg.m_coder.sf_metadata x0_data x0_schema)))) → ((((((40 : Int) ≤ (MakotoPkg.m_coder.sf_offset (MakotoPkg.m_coder.sf_declared x0_data) x0_alignment)) ∧ ((MakotoPkg.m_coder.sf_offset (MakotoPkg.m_coder.sf_declared x0_data) x0_alignment) ≤ x0_used)) ∧ ((MakotoPkg.m_coder.sf_word x0_data (23 : Int) (8 : Int)) = (x0_used - (MakotoPkg.m_coder.sf_offset (MakotoPkg.m_coder.sf_declared x0_data) x0_alignment)))) ∧ (MakotoPkg.m_coder.sf_padded x0_data (MakotoPkg.m_coder.sf_offset (MakotoPkg.m_coder.sf_declared x0_data) x0_alignment))) ∧ ((MakotoPkg.m_coder.sf_word x0_data (31 : Int) (8 : Int)) = (MakotoPkg.m_coder.sf_checksum x0_data (MakotoPkg.m_coder.sf_offset (MakotoPkg.m_coder.sf_declared x0_data) x0_alignment) x0_used))))

def m_coder.sf_wrote (x0_before : List Int) (x0_after : List Int) (x0_at : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_at) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

end MakotoPkg
'
defs=$base
mod=MakotoPkg.m_coder
ty="$mod.T_Layout"
vars="∀ (x0_type : List Int) (x0_buffer : List Int) (x0_start : List Int) (x0_source : List Int) (x0_one : List Int) (x0_edited : List Int) (x0_direct : List Int) (x0_built : List Int) (x0_left : $ty) (x0_right : $ty) (x0_written : Option Int) (x0_sealed : Option Int) (x0_pos : Int) (x0_next : Int),
  (h1 : x0_type = (List.replicate (16 : Nat) (9 : Int))) →
  (h2 : x0_buffer = (List.replicate (52 : Nat) (99 : Int))) →
  (h3 : x0_start = (List.replicate (52 : Nat) (99 : Int))) →
  (h4 : x0_source = ([(3 : Int), (4 : Int)] : List Int)) →
  (h5 : x0_pos = (48 : Int)) →
  (h6 : x0_next = (49 : Int)) →
  (h7 : x0_one = (Makoto.Seq.update x0_start x0_pos (3 : Int))) →
  (h8 : x0_edited = (Makoto.Seq.update x0_one x0_next (4 : Int))) →
  (h9 : x0_left = $ty.v_Compact) →
  (h10 : x0_right = $ty.v_Compact) →
  (h26 : ((0 : Int) ≤ (Makoto.Seq.len x0_direct)) ∧ (((Makoto.Seq.len x0_direct) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_direct)) → (((0 : Int) ≤ (Makoto.Seq.get x0_direct w0)) ∧ ((Makoto.Seq.get x0_direct w0) ≤ (255 : Int))))))) →
  (h27 : (Makoto.Seq.len x0_direct) = (Makoto.Seq.len x0_buffer)) →
  (h28 : match x0_written with | some b0_n => ((((((((((((((40 : Int) + (2 : Int)) ≤ b0_n) ∧ (b0_n ≤ (Makoto.Seq.len x0_direct))) ∧ ((Makoto.Seq.len x0_type) = (16 : Int))) ∧ ((2 : Int) ≤ (Makoto.Seq.len x0_source))) ∧ ((2 : Int) ≤ (67108864 : Int))) ∧ (b0_n = (($mod.sf_offset x0_left (16 : Int)) + (2 : Int)))) ∧ ($mod.sf_valid x0_direct b0_n x0_type (16 : Int))) ∧ (($mod.sf_declared x0_direct) = x0_left)) ∧ ($mod.sf_wrote x0_buffer x0_direct (0 : Int) b0_n)) ∧ (∀ b4_j : Int, (((0 : Int) ≤ b4_j) ∧ (b4_j < (2 : Int))) → ((Makoto.Seq.get x0_direct (($mod.sf_offset x0_left (16 : Int)) + b4_j)) = (Makoto.Seq.get x0_source b4_j)))) ∧ (∀ b5_j : Int, (((0 : Int) ≤ b5_j) ∧ (b5_j < (8 : Int))) → ((Makoto.Seq.get x0_direct ((23 : Int) + b5_j)) = (((2 : Int) / (Makoto.pow2 (b5_j * (8 : Int)))) % (256 : Int))))) ∧ (∀ b6_j : Int, (((0 : Int) ≤ b6_j) ∧ (b6_j < (8 : Int))) → ((Makoto.Seq.get x0_direct ((31 : Int) + b6_j)) = ((($mod.sf_checksum x0_source (0 : Int) (2 : Int)) / (Makoto.pow2 (b6_j * (8 : Int)))) % (256 : Int))))) | none => ((x0_direct = x0_buffer) ∧ (((2 : Int) > (Makoto.Seq.len x0_source)) ∨ (¬($mod.sf_fits (Makoto.Seq.len x0_direct) (Makoto.Seq.len x0_type) ($mod.sf_offset x0_left (16 : Int)) (($mod.sf_offset x0_left (16 : Int)) + (2 : Int))))))) →
  (h50 : ((0 : Int) ≤ (Makoto.Seq.len x0_built)) ∧ (((Makoto.Seq.len x0_built) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_built)) → (((0 : Int) ≤ (Makoto.Seq.get x0_built w0)) ∧ ((Makoto.Seq.get x0_built w0) ≤ (255 : Int))))))) →
  (h51 : (Makoto.Seq.len x0_built) = (Makoto.Seq.len x0_edited)) →
  (h52 : match x0_sealed with | some b0_n => ((((((b0_n = (50 : Int)) ∧ (((40 : Int) ≤ b0_n) ∧ (b0_n ≤ (Makoto.Seq.len x0_built)))) ∧ ((Makoto.Seq.len x0_type) = (16 : Int))) ∧ ($mod.sf_valid x0_built b0_n x0_type (16 : Int))) ∧ (($mod.sf_declared x0_built) = x0_right)) ∧ ($mod.sf_wrote x0_edited x0_built (0 : Int) ($mod.sf_offset x0_right (16 : Int)))) | none => ((x0_built = x0_edited) ∧ (¬($mod.sf_fits (Makoto.Seq.len x0_built) (Makoto.Seq.len x0_type) ($mod.sf_offset x0_right (16 : Int)) (50 : Int))))) →
  ((x0_written = (some (50 : Int))) ∧ (x0_sealed = x0_written)) ∧ (x0_built = x0_direct)"
dense=$(printf '%s\n' "$vars" | sed 's/v_Compact/v_Dense/g;s/(48 : Int)/(40 : Int)/g;s/(49 : Int)/(41 : Int)/g;s/(50 : Int)/(42 : Int)/g')
claim 0 compact "$vars"
claim 0 dense "$dense"
mutate() {
    changed=$(printf '%s\n' "$3" | sed "$2")
    [ "$changed" != "$3" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate changed_source '/(h4 /s/(4 :/(9 :/' "$vars"
mutate changed_target '/(h8 /s/(4 :/(8 :/' "$vars"
mutate different_tail '/(h2 /s/99 :/98 :/' "$dense"
mutate shorter '/(h2 /s/52 :/51 :/' "$vars"
mutate other_position '/(h6 /s/49 :/50 :/' "$vars"
mutate changed_layout '/(h10 /s/v_Compact/v_Fixed/' "$vars"
mutate missing_data '/(h4 /d' "$dense"
mutate unknown_buffer '/(h3 /d' "$vars"
mutate too_large '/(h3 /s/52 :/65 :/' "$vars"
mutate wrong_write '/(h28 /s/sf_valid/sf_other/g' "$vars"
mutate wrong_offset '/(h52 /s/(16 : Int)/(32 : Int)/g' "$vars"
mutate mismatched_capacity '/(h27 /d' "$vars"
mutate unknown_extent '/(h51 /d' "$vars"
mutate missing_domain '/(h26 /d' "$vars"
mutate no_postcondition '/(h52 /d' "$vars"
mutate wrong_count '/x0_written =/s/(50 :/(49 :/' "$vars"
mutate other_effect '/(h52 /s/sf_wrote/sf_changed/g' "$vars"
bad_model() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$3"
    defs=$base
}
bad_model unsupported_header 's/get x0_data (0 : Int)/get x0_data (6 : Int)/' "$vars"
bad_model other_padding 's/b3_i < x0_start/b3_i < (40 : Int)/' "$vars"
bad_model stale_layout 's/then MakotoPkg.m_coder.T_Layout.v_Dense/then MakotoPkg.m_coder.T_Layout.v_Fixed/' "$dense"
bad_model wrong_effect 's/b4_i ≥ x0_next/b4_i > x0_next/' "$vars"
bad_model changed_fold 's/x0_end - (1 : Int)/x0_end - (2 : Int)/' "$vars"
bad_model shorter_word 's/x0_count ≤ (8/x0_count ≤ (4/' "$vars"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Prepared frame equality controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = bc3bca62385166aee77cf2151d31731ea85b1c6d167c4e9c9adc5f12b1c1ed71 ]
    grep -q '^total 2804 .* prepared 1 open 79$' "$tmp/out"
    echo 'Matched the ordered list of 79 open Norito statements.'
fi
