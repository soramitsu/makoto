#!/bin/sh
# Check a modified payload, a changed stored word and restored bytes.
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
    "$derive" archive-coverage-v107 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* compared 1 open 0$' "$tmp/out"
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
vars="∀ (x0_prior : List Int) (x0_post : List Int) (x0_alias : List Int) (x0_data : List Int) (x0_mode : $ty) (x0_schema : List Int) (x0_edit : List Int) (x0_final : List Int) (x0_pos : Int) (x0_second : Int) (x0_old : Int) (x0_new : Int) (x0_other : List Int) (x0_write : Option Int) (x0_finish : Option Int) (x0_read : Option $view),
  (h1 : x0_alias = x0_post) →
  (h2 : x0_mode = $ty.v_Compact) →
  (h3 : x0_finish = x0_write) →
  (h4 : x0_finish = (some (51 : Int))) →
  (h5 : x0_schema = (List.replicate (16 : Nat) (5 : Int))) →
  (h6 : x0_other = (List.replicate (16 : Nat) (8 : Int))) →
  (h13 : match x0_write with | some b0_n => ((((((((((((((40 : Int) + (3 : Int)) ≤ b0_n) ∧ (b0_n ≤ (Makoto.Seq.len x0_post))) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ ((3 : Int) ≤ (Makoto.Seq.len x0_data))) ∧ ((3 : Int) ≤ (67108864 : Int))) ∧ (b0_n = (($mod.sf_offset x0_mode (16 : Int)) + (3 : Int)))) ∧ ($mod.sf_valid x0_post b0_n x0_schema (16 : Int))) ∧ (($mod.sf_declared x0_post) = x0_mode)) ∧ ($mod.sf_wrote x0_prior x0_post (0 : Int) b0_n)) ∧ (∀ b4_j : Int, (((0 : Int) ≤ b4_j) ∧ (b4_j < (3 : Int))) → ((Makoto.Seq.get x0_post (($mod.sf_offset x0_mode (16 : Int)) + b4_j)) = (Makoto.Seq.get x0_data b4_j)))) ∧ (∀ b5_j : Int, (((0 : Int) ≤ b5_j) ∧ (b5_j < (8 : Int))) → ((Makoto.Seq.get x0_post ((23 : Int) + b5_j)) = (((3 : Int) / (Makoto.pow2 (b5_j * (8 : Int)))) % (256 : Int))))) ∧ (∀ b6_j : Int, (((0 : Int) ≤ b6_j) ∧ (b6_j < (8 : Int))) → ((Makoto.Seq.get x0_post ((31 : Int) + b6_j)) = ((($mod.sf_checksum x0_data (0 : Int) (3 : Int)) / (Makoto.pow2 (b6_j * (8 : Int)))) % (256 : Int))))) | none => ((x0_post = x0_prior) ∧ (((3 : Int) > (Makoto.Seq.len x0_data)) ∨ (¬($mod.sf_fits (Makoto.Seq.len x0_post) (Makoto.Seq.len x0_schema) ($mod.sf_offset x0_mode (16 : Int)) (($mod.sf_offset x0_mode (16 : Int)) + (3 : Int))))))) →
  (h14 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_post)) → (((0 : Int) ≤ (Makoto.Seq.get x0_post w0)) ∧ ((Makoto.Seq.get x0_post w0) ≤ (255 : Int))))) →
  (h15 : x0_data = ([(8 : Int), (10 : Int), (11 : Int)] : List Int)) →
  (h16 : x0_pos = (49 : Int)) →
  (h17 : x0_edit = (Makoto.Seq.update x0_alias x0_pos (10 : Int))) →
  (h20 : match x0_read with | some b0_f => (((((((((40 : Int) ≤ b0_f.f_start) ∧ (b0_f.f_start ≤ (51 : Int))) ∧ ((51 : Int) ≤ (Makoto.Seq.len x0_final))) ∧ ((Makoto.Seq.len x0_schema) = (16 : Int))) ∧ (((51 : Int) - b0_f.f_start) ≤ (67108864 : Int))) ∧ ($mod.sf_valid x0_final (51 : Int) x0_schema (16 : Int))) ∧ (b0_f.f_layout = ($mod.sf_declared x0_final))) ∧ (b0_f.f_start = ($mod.sf_offset b0_f.f_layout (16 : Int)))) | none => (¬($mod.sf_valid x0_final (51 : Int) x0_schema (16 : Int)))) →"
payload="$vars
  (h21 : x0_second = (50 : Int)) →
  (h22 : x0_final = (Makoto.Seq.update x0_edit x0_second (10 : Int))) →
  x0_read = (none : Option $view)"
checksum="$vars
  (h21 : x0_second = (38 : Int)) →
  (h22 : x0_old = (Makoto.Seq.get x0_edit x0_second)) →
  (h23 : x0_new = (Makoto.bxor (8 : Nat) false x0_old (8 : Int))) →
  (h24 : x0_final = (Makoto.Seq.update x0_edit x0_second x0_new)) →
  x0_read = (none : Option $view)"
claim 0 changed_body "$payload"
claim 0 changed_header "$checksum"
mutate() {
    changed=$(printf '%s\n' "$3" | sed "$2")
    [ "$changed" != "$3" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate restored '/(h22 /s/(10 :/(11 :/' "$payload"
mutate no_delta '/(h23 /s/(8 : Int)/(0 : Int)/' "$checksum"
mutate no_body '/(h15 /d' "$payload"
mutate first_byte '/(h21 /s/(50 :/(49 :/' "$payload"
mutate wrong_bitword '/(h23 /s/8 : Nat/16 : Nat/' "$checksum"
mutate other_index '/(h22 /s/x0_second/x0_pos/' "$checksum"
mutate other_base '/(h22 /s/x0_edit/x0_alias/' "$checksum"
mutate moved '/(h21 /s/(38 :/(48 :/' "$checksum"
mutate unknown_mask '/(h23 /s/(8 : Int)/x0_pos/' "$checksum"
mutate too_wide '/(h23 /s/(8 : Int)/(256 : Int)/' "$checksum"
mutate no_store '/(h22 /d' "$payload"
mutate unknown_value '/(h23 /d' "$checksum"
mutate index_out '/(h21 /s/(50 :/(51 :/' "$payload"
mutate split_model '/(h13 /s/sf_checksum/sf_other/g' "$payload"
mutate other_source '/(h22 /s/x0_edit/x0_prior/' "$payload"
mutate no_domain '/(h14 /d' "$checksum"
bad_model() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$3"
    defs=$base
}
bad_model wrong_step 's/x0_word \/ (16/x0_word \/ (8/' "$payload"
bad_model other_checksum 's/sf_checksum x0_data (MakotoPkg/sf_other x0_data (MakotoPkg/' "$checksum"
bad_model incorrect_count 's/x0_count ≤ (8/x0_count ≤ (4/' "$payload"
bad_model overflow_table 's/\[(0 : Int), (9051005139383707209/[(0 : Int), (18446744073709551616/' "$checksum"
bad_model reduced_domain 's/x0_end ≤ (Makoto.Seq.len x0_data)/x0_end < (Makoto.Seq.len x0_data)/' "$payload"
bad_model alternate_end 's/x0_end - (1 : Int)/x0_end - (2 : Int)/' "$checksum"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Frame checksum comparison controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 2438f1c36c2ad58d624788b0080302dc694a6c08af9ed66178f08c2e23a47539 ]
    grep -q '^total 2804 .* compared 2 open 86$' "$tmp/out"
    echo 'Matched the ordered list of 86 open Norito statements.'
fi
