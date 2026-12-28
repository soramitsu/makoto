#!/bin/sh
# Check flags, metadata, padding, payload bytes and unchanged data past the returned extent.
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
    "$derive" archive-coverage-v104 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* viewed 1 open 0$' "$tmp/out"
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
view="$mod.T_View"
vars="∀ (x0_prior : List Int) (x0_post : List Int) (x0_alias : List Int) (x0_data : List Int) (x0_mode : $ty) (x0_schema : List Int) (x0_other : List Int) (x0_write : Option Int) (x0_finish : Option Int) (x0_read : Option $view),
  (h1 : x0_alias = x0_post) →
  (h2 : x0_mode = $ty.v_Compact) →
  (h3 : x0_finish = x0_write) →
  (h4 : x0_finish = (some (51 : Int))) →
  (h5 : x0_schema = (List.replicate (16 : Nat) (5 : Int))) →
  (h6 : x0_other = (List.replicate (16 : Nat) (8 : Int))) →
  (h13 : match x0_write with | some b0_n => ((((((((((((((40 : Int) + (3 : Int)) ≤ b0_n) ∧ (b0_n ≤ (Makoto.Seq.len x0_post))) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ ((3 : Int) ≤ (Makoto.Seq.len x0_data))) ∧ ((3 : Int) ≤ (67108864 : Int))) ∧ (b0_n = (($mod.sf_offset x0_mode (16 : Int)) + (3 : Int)))) ∧ ($mod.sf_valid x0_post b0_n x0_schema (16 : Int))) ∧ (($mod.sf_declared x0_post) = x0_mode)) ∧ ($mod.sf_wrote x0_prior x0_post (0 : Int) b0_n)) ∧ (∀ b4_j : Int, (((0 : Int) ≤ b4_j) ∧ (b4_j < (3 : Int))) → ((Makoto.Seq.get x0_post (($mod.sf_offset x0_mode (16 : Int)) + b4_j)) = (Makoto.Seq.get x0_data b4_j)))) ∧ (∀ b5_j : Int, (((0 : Int) ≤ b5_j) ∧ (b5_j < (8 : Int))) → ((Makoto.Seq.get x0_post ((23 : Int) + b5_j)) = (((3 : Int) / (Makoto.pow2 (b5_j * (8 : Int)))) % (256 : Int))))) ∧ (∀ b6_j : Int, (((0 : Int) ≤ b6_j) ∧ (b6_j < (8 : Int))) → ((Makoto.Seq.get x0_post ((31 : Int) + b6_j)) = ((($mod.sf_checksum x0_data (0 : Int) (3 : Int)) / (Makoto.pow2 (b6_j * (8 : Int)))) % (256 : Int))))) | none => ((x0_post = x0_prior) ∧ (((3 : Int) > (Makoto.Seq.len x0_data)) ∨ (¬($mod.sf_fits (Makoto.Seq.len x0_post) (Makoto.Seq.len x0_schema) ($mod.sf_offset x0_mode (16 : Int)) (($mod.sf_offset x0_mode (16 : Int)) + (3 : Int))))))) →
  (h14 : x0_data = ([(99 : Int), (45 : Int), (21 : Int)] : List Int)) →
  (h15 : x0_prior = (List.replicate (52 : Nat) (71 : Int))) →"
padding="$vars
  (((Makoto.Seq.get x0_alias (40 : Int)) = (0 : Int)) ∧ ((Makoto.Seq.get x0_alias (47 : Int)) = (0 : Int))) ∧ ((Makoto.Seq.get x0_alias (48 : Int)) = (99 : Int))"
flags="$vars
  ((Makoto.Seq.get x0_alias (5 : Int)) = (0 : Int)) ∧ ((Makoto.Seq.get x0_alias (39 : Int)) = (2 : Int))"
boundaries="$vars
  ((Makoto.Seq.get x0_alias (50 : Int)) = (21 : Int)) ∧ ((Makoto.Seq.get x0_alias (51 : Int)) = (71 : Int))"
metadata="$vars
  ((((Makoto.Seq.get x0_alias (6 : Int)) = (5 : Int)) ∧ ((Makoto.Seq.get x0_alias (22 : Int)) = (0 : Int))) ∧ ((Makoto.Seq.get x0_alias (23 : Int)) = (3 : Int))) ∧ ((Makoto.Seq.get x0_alias (24 : Int)) = (0 : Int))"
claim 0 padding "$padding"
claim 0 flags "$flags"
claim 0 boundaries "$boundaries"
claim 0 metadata "$metadata"
mutate() {
    changed=$(printf '%s\n' "$3" | sed "$2")
    [ "$changed" != "$3" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate nonzero_pad 's/get x0_alias (47 : Int)) = (0/get x0_alias (47 : Int)) = (1/' "$padding"
mutate bad_payload 's/get x0_alias (48 : Int)) = (99/get x0_alias (48 : Int)) = (98/' "$padding"
mutate empty '/(h14 /d' "$padding"
mutate incorrect_layout '/(h2 /s/v_Compact/v_Fixed/' "$flags"
mutate wrong_flag 's/get x0_alias (39 : Int)) = (2/get x0_alias (39 : Int)) = (0/' "$flags"
mutate wrong_minor 's/get x0_alias (5 : Int)) = (0/get x0_alias (5 : Int)) = (1/' "$flags"
mutate other_write '/(h13 /s/x0_post/x0_prior/g' "$boundaries"
mutate beyond 's/get x0_alias (51/get x0_alias (52/' "$boundaries"
mutate wrong_old '/(h15 /s/71 : Int/74 : Int/' "$boundaries"
mutate wrong_child '/(h14 /s/21 : Int/22 : Int/' "$boundaries"
mutate other_schema '/(h5 /s/5 : Int/3 : Int/' "$metadata"
mutate unknown_checksum 's/get x0_alias (24/get x0_alias (31/' "$metadata"
mutate invalid_size 's/get x0_alias (23 : Int)) = (3/get x0_alias (23 : Int)) = (4/' "$metadata"
mutate no_offset '/(h4 /d' "$padding"
mutate unresolved '/(h2 /d' "$metadata"
bad_model() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$3"
    defs=$base
}
bad_model other_padding 's/b3_i < x0_start/b3_i < (40 : Int)/' "$padding"
bad_model changed_flags 's/then MakotoPkg.m_coder.T_Layout.v_Dense/then MakotoPkg.m_coder.T_Layout.v_Fixed/' "$flags"
bad_model stale_end 's/b4_i ≥ x0_next/b4_i > x0_next/' "$boundaries"
bad_model missing_marker 's/39 : Int/38 : Int/g' "$flags"
bad_model other_offset 's/x0_alignment = (16/x0_alignment = (32/' "$metadata"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Frame observations controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = bb021f5e84cb4236dcf6e7b4cd27c578608c8b59e5ff188a90a0817941464f92 ]
    grep -q '^total 2804 .* viewed 3 open 92$' "$tmp/out"
    echo 'Matched the ordered list of 92 open Norito statements.'
fi
