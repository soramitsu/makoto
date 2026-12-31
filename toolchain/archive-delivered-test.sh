#!/bin/sh
# Check size projection, checksum step sequences and an oversized length octet.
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
    "$derive" archive-coverage-v109 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* delivered 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

inductive m_coder.T_Layout where
  | v_Fixed | v_Compact | v_Dense
deriving DecidableEq

structure m_coder.T_View where
  f_layout : MakotoPkg.m_coder.T_Layout
  f_size : Int
  f_checksum : Int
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
vars="∀ (x0_type : List Int) (x0_input : List Int) (x0_mode : $ty) (cr3 : Option Int) (x0_post : List Int) (x0_archive : List Int) (t1_0 : Option Int) (x0_sealed : Option Int) (cr5 : Int) (t2_0 : Int) (x0_first : Int) (cr7 : Int) (t3_0 : Int) (x0_second : Int) (cr9 : Int) (t4_0 : Int) (x0_crc : Int) (cr11 : Option $view) (t5_0 : Option $view) (x0_header : Option $view) (t6_0 : Int) (x0_edited : List Int) (cr17 : Option $view) (t7_0 : Option $view) (x0_huge : Option $view),
  (h1 : x0_type = (List.replicate (16 : Nat) (7 : Int))) →
  (h3 : x0_input = (List.replicate (42 : Nat) (29 : Int))) →
  (h5 : x0_mode = $ty.v_Fixed) →
  (h7 : ((0 : Int) ≤ (Makoto.Seq.len x0_post)) ∧ (((Makoto.Seq.len x0_post) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_post)) → (((0 : Int) ≤ (Makoto.Seq.get x0_post w0)) ∧ ((Makoto.Seq.get x0_post w0) ≤ (255 : Int))))))) →
  (h8 : (Makoto.Seq.len x0_post) = (Makoto.Seq.len x0_input)) →
  (h9 : match cr3 with | some b0_n => ((((((b0_n = (42 : Int)) ∧ (((40 : Int) ≤ b0_n) ∧ (b0_n ≤ (Makoto.Seq.len x0_post)))) ∧ ((Makoto.Seq.len x0_type) = (16 : Int))) ∧ ($mod.sf_valid x0_post b0_n x0_type (8 : Int))) ∧ (($mod.sf_declared x0_post) = x0_mode)) ∧ ($mod.sf_wrote x0_input x0_post (0 : Int) ($mod.sf_offset x0_mode (8 : Int)))) | none => ((x0_post = x0_input) ∧ (¬($mod.sf_fits (Makoto.Seq.len x0_post) (Makoto.Seq.len x0_type) ($mod.sf_offset x0_mode (8 : Int)) (42 : Int))))) →
  (h11 : x0_archive = x0_post) →
  (h12 : t1_0 = cr3) →
  (h13 : x0_sealed = t1_0) →"
prefix="$vars
  (h16 : cr5 = ($mod.sf_step (0 : Int) (29 : Int))) →
  (h17 : t2_0 = cr5) →
  (h18 : x0_first = t2_0) →
  (h21 : cr7 = ($mod.sf_step x0_first (29 : Int))) →
  (h22 : t3_0 = cr7) →
  (h23 : x0_second = t3_0) →
  (h31 : match cr11 with | some b0_h => (((((((((((((((Makoto.Seq.len x0_archive) ≥ (40 : Int)) ∧ ((Makoto.Seq.len x0_type) = (16 : Int))) ∧ (b0_h.f_size ≤ (67108864 : Int))) ∧ ((Makoto.Seq.get x0_archive (0 : Int)) = (78 : Int))) ∧ ((Makoto.Seq.get x0_archive (1 : Int)) = (82 : Int))) ∧ ((Makoto.Seq.get x0_archive (2 : Int)) = (84 : Int))) ∧ ((Makoto.Seq.get x0_archive (3 : Int)) = (48 : Int))) ∧ ((Makoto.Seq.get x0_archive (4 : Int)) = (0 : Int))) ∧ ((Makoto.Seq.get x0_archive (22 : Int)) = (0 : Int))) ∧ (∀ b1_i : Int, (((0 : Int) ≤ b1_i) ∧ (b1_i < (16 : Int))) → ((Makoto.Seq.get x0_archive ((6 : Int) + b1_i)) = (Makoto.Seq.get x0_type b1_i)))) ∧ ($mod.sf_metadata x0_archive x0_type)) ∧ (b0_h.f_layout = ($mod.sf_declared x0_archive))) ∧ (b0_h.f_size = ($mod.sf_word x0_archive (23 : Int) (8 : Int)))) ∧ (b0_h.f_checksum = ($mod.sf_word x0_archive (31 : Int) (8 : Int)))) | none => (¬($mod.sf_metadata x0_archive x0_type))) →
  (h32 : t5_0 = cr11) →
  (h33 : x0_header = t5_0) →
  (h35 : x0_sealed = (some (42 : Int))) →
  x0_header = (some ({ f_layout := $ty.v_Fixed, f_size := (2 : Int), f_checksum := x0_second } : $view))"
huge="$vars
  (h37 : t6_0 = (30 : Int)) →
  (h40 : x0_edited = (Makoto.Seq.update x0_archive t6_0 (1 : Int))) →
  (h43 : match cr17 with | some b0_h => (((((((((((((((Makoto.Seq.len x0_edited) ≥ (40 : Int)) ∧ ((Makoto.Seq.len x0_type) = (16 : Int))) ∧ (b0_h.f_size ≤ (67108864 : Int))) ∧ ((Makoto.Seq.get x0_edited (0 : Int)) = (78 : Int))) ∧ ((Makoto.Seq.get x0_edited (1 : Int)) = (82 : Int))) ∧ ((Makoto.Seq.get x0_edited (2 : Int)) = (84 : Int))) ∧ ((Makoto.Seq.get x0_edited (3 : Int)) = (48 : Int))) ∧ ((Makoto.Seq.get x0_edited (4 : Int)) = (0 : Int))) ∧ ((Makoto.Seq.get x0_edited (22 : Int)) = (0 : Int))) ∧ (∀ b1_i : Int, (((0 : Int) ≤ b1_i) ∧ (b1_i < (16 : Int))) → ((Makoto.Seq.get x0_edited ((6 : Int) + b1_i)) = (Makoto.Seq.get x0_type b1_i)))) ∧ ($mod.sf_metadata x0_edited x0_type)) ∧ (b0_h.f_layout = ($mod.sf_declared x0_edited))) ∧ (b0_h.f_size = ($mod.sf_word x0_edited (23 : Int) (8 : Int)))) ∧ (b0_h.f_checksum = ($mod.sf_word x0_edited (31 : Int) (8 : Int)))) | none => (¬($mod.sf_metadata x0_edited x0_type))) →
  (h44 : t7_0 = cr17) →
  (h45 : x0_huge = t7_0) →
  x0_huge = (none : Option $view)"
claim 0 header "$prefix"
claim 0 high_byte "$huge"
mutate() {
    changed=$(printf '%s\n' "$3" | sed "$2")
    [ "$changed" != "$3" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate alternate_call '/(h21 /s/sf_step/sf_other/' "$prefix"
mutate different_byte '/(h21 /s/29 :/28 :/' "$prefix"
mutate first_value '/(h16 /s/(0 :/(1 :/' "$prefix"
mutate too_short 's/f_checksum := x0_second/f_checksum := x0_first/' "$prefix"
mutate wrong_declared 's/f_layout := .*v_Fixed/f_layout := Wrong/' "$prefix"
mutate different_marker '/(h5 /s/v_Fixed/v_Compact/' "$prefix"
mutate absent_write '/(h35 /d' "$prefix"
mutate changed_size 's/f_size := (2/f_size := (1/' "$prefix"
mutate wrong_range '/(h3 /s/29 :/28 :/' "$prefix"
mutate other_word '/(h31 /s/sf_word/sf_alternate/g' "$prefix"
mutate stale_alias '/(h11 /s/x0_post/x0_input/' "$prefix"
mutate lookup '/(h37 /s/30 :/23 :/' "$huge"
mutate zero_octet '/(h40 /s/1 :/0 :/' "$huge"
mutate non_byte '/(h40 /s/1 :/256 :/' "$huge"
mutate stale_length '/(h8 /d' "$huge"
mutate missing_domain '/(h7 /d' "$huge"
mutate no_store '/(h40 /d' "$huge"
mutate changed_capacity '/(h43 /s/67108864 :/18446744073709551615 :/' "$huge"
mutate bad_fold '/(h31 /s/b0_h/x0_first/g' "$prefix"
bad_model() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$3"
    defs=$base
}
bad_model displaced_last 's/x0_end - (1 : Int)/x0_end - (2 : Int)/g' "$prefix"
bad_model changed_initial 's/then (0 : Int) else (MakotoPkg.m_coder.sf_step/then (1 : Int) else (MakotoPkg.m_coder.sf_step/' "$prefix"
bad_model improper_effect 's/b4_i ≥ x0_next/b4_i > x0_next/' "$prefix"
bad_model wrong_word 's/b3_last \* (8 : Int)/b3_last * (7 : Int)/' "$huge"
bad_model unknown_field 's/f_size : Int/f_extent : Int/' "$huge"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Header size and checksum controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 5fc14720304280b42f1baac3a0713eb4095ded428a38723b74f4ad2900c98ba3 ]
    grep -q '^total 2804 .* delivered 2 open 82$' "$tmp/out"
    echo 'Matched the ordered list of 82 open Norito statements.'
fi
