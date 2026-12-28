#!/bin/sh
# Check isolated changes to the declared length and exact limits under guarded option extraction.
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
    "$derive" archive-coverage-v108 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* streaming 1 open 0$' "$tmp/out"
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
vars="∀ (x0_type : List Int) (x0_prior : List Int) (x0_mode : $ty) (x0_write : Option Int) (x0_post : List Int) (x0_sealed_bytes : List Int) (t1_0 : Option Int) (x0_sealed : Option Int) (x0_buffer : List Int) (x0_edited : List Int) (x0_read : Option $view) (x0_handle : Option $view) (x0_v : $view) (t3_0 : $view) (x0_parsed : $view) (x0_lower : Option $view) (t4_0 : Option $view) (x0_too_large : Option $view) (x0_common : Option $view) (t5_0 : Option $view) (x0_default_bound : Option $view) (t6_0 : Int) (x0_flags : List Int) (x0_changed : Option $view) (t7_0 : Option $view) (x0_bad_flags : Option $view),
  (h5 : x0_mode = $ty.v_Compact) →
  (h9 : match x0_write with | some b0_n => ((((((b0_n = (40 : Int)) ∧ (((40 : Int) ≤ b0_n) ∧ (b0_n ≤ (Makoto.Seq.len x0_post)))) ∧ ((Makoto.Seq.len x0_type) = (16 : Int))) ∧ ($mod.sf_valid x0_post b0_n x0_type (8 : Int))) ∧ (($mod.sf_declared x0_post) = x0_mode)) ∧ ($mod.sf_wrote x0_prior x0_post (0 : Int) ($mod.sf_offset x0_mode (8 : Int)))) | none => ((x0_post = x0_prior) ∧ (¬($mod.sf_fits (Makoto.Seq.len x0_post) (Makoto.Seq.len x0_type) ($mod.sf_offset x0_mode (8 : Int)) (40 : Int))))) →
  (h11 : x0_sealed_bytes = x0_post) →
  (h12 : t1_0 = x0_write) →
  (h13 : x0_sealed = t1_0) →
  (h15 : x0_sealed = (some (40 : Int))) →
  (h18 : $mod.sf_wrote x0_sealed_bytes x0_buffer (23 : Int) ((23 : Int) + (8 : Int))) →
  (h19 : ($mod.sf_word x0_buffer (23 : Int) (8 : Int)) = (67109001 : Int)) →
  (h21 : x0_edited = x0_buffer) →
  (h23 : match x0_read with | some b0_h => ((((($mod.sf_bounded_metadata x0_edited x0_type (67109001 : Int)) ∧ (b0_h.f_size ≤ (67109001 : Int))) ∧ (b0_h.f_layout = ($mod.sf_declared x0_edited))) ∧ (b0_h.f_size = ($mod.sf_word x0_edited (23 : Int) (8 : Int)))) ∧ (b0_h.f_checksum = ($mod.sf_word x0_edited (31 : Int) (8 : Int)))) | none => (¬($mod.sf_bounded_metadata x0_edited x0_type (67109001 : Int)))) →
  (h24 : x0_handle = x0_read) →"
unreachable="$vars
  (h25 : (Option.isSome x0_handle) = false) →
  False"
limits="$vars
  (h25 : (Option.isSome x0_handle) = true) →
  (h26 : ((Option.isSome x0_handle) = true) → (x0_handle = (some x0_v))) →
  (h28 : ((Option.isSome x0_handle) = true) → (t3_0 = x0_v)) →
  (h30 : x0_parsed = t3_0) →
  (h33 : match x0_lower with | some b0_h => ((((($mod.sf_bounded_metadata x0_edited x0_type (67109000 : Int)) ∧ (b0_h.f_size ≤ (67109000 : Int))) ∧ (b0_h.f_layout = ($mod.sf_declared x0_edited))) ∧ (b0_h.f_size = ($mod.sf_word x0_edited (23 : Int) (8 : Int)))) ∧ (b0_h.f_checksum = ($mod.sf_word x0_edited (31 : Int) (8 : Int)))) | none => (¬($mod.sf_bounded_metadata x0_edited x0_type (67109000 : Int)))) →
  (h34 : t4_0 = x0_lower) →
  (h35 : x0_too_large = t4_0) →
  (h38 : match x0_common with | some b0_h => (((((((((((((((Makoto.Seq.len x0_edited) ≥ (40 : Int)) ∧ ((Makoto.Seq.len x0_type) = (16 : Int))) ∧ (b0_h.f_size ≤ (67108864 : Int))) ∧ ((Makoto.Seq.get x0_edited (0 : Int)) = (78 : Int))) ∧ ((Makoto.Seq.get x0_edited (1 : Int)) = (82 : Int))) ∧ ((Makoto.Seq.get x0_edited (2 : Int)) = (84 : Int))) ∧ ((Makoto.Seq.get x0_edited (3 : Int)) = (48 : Int))) ∧ ((Makoto.Seq.get x0_edited (4 : Int)) = (0 : Int))) ∧ ((Makoto.Seq.get x0_edited (22 : Int)) = (0 : Int))) ∧ (∀ b1_i : Int, (((0 : Int) ≤ b1_i) ∧ (b1_i < (16 : Int))) → ((Makoto.Seq.get x0_edited ((6 : Int) + b1_i)) = (Makoto.Seq.get x0_type b1_i)))) ∧ ($mod.sf_metadata x0_edited x0_type)) ∧ (b0_h.f_layout = ($mod.sf_declared x0_edited))) ∧ (b0_h.f_size = ($mod.sf_word x0_edited (23 : Int) (8 : Int)))) ∧ (b0_h.f_checksum = ($mod.sf_word x0_edited (31 : Int) (8 : Int)))) | none => (¬($mod.sf_metadata x0_edited x0_type))) →
  (h39 : t5_0 = x0_common) →
  (h40 : x0_default_bound = t5_0) →
  (h42 : t6_0 = (39 : Int)) →
  (h45 : x0_flags = (Makoto.Seq.update x0_edited t6_0 (255 : Int))) →
  (h48 : match x0_changed with | some b0_h => ((((($mod.sf_bounded_metadata x0_flags x0_type (67109001 : Int)) ∧ (b0_h.f_size ≤ (67109001 : Int))) ∧ (b0_h.f_layout = ($mod.sf_declared x0_flags))) ∧ (b0_h.f_size = ($mod.sf_word x0_flags (23 : Int) (8 : Int)))) ∧ (b0_h.f_checksum = ($mod.sf_word x0_flags (31 : Int) (8 : Int)))) | none => (¬($mod.sf_bounded_metadata x0_flags x0_type (67109001 : Int)))) →
  (h49 : t7_0 = x0_changed) →
  (h50 : x0_bad_flags = t7_0) →
  (((x0_parsed.f_size = (67109001 : Int)) ∧ (x0_too_large = (none : Option $view))) ∧ (x0_default_bound = (none : Option $view))) ∧ (x0_bad_flags = (none : Option $view))"
claim 0 impossible "$unreachable"
claim 0 limits "$limits"
mutate() {
    changed=$(printf '%s\n' "$3" | sed "$2")
    [ "$changed" != "$3" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate reachable '/(h25 /s/= false/= true/' "$unreachable"
mutate too_large '/(h19 /s/67109001 :/67109002 :/' "$unreachable"
mutate lower_limit '/(h23 /s/67109001 :/67109000 :/g' "$unreachable"
mutate failed_seal '/(h15 /d' "$unreachable"
mutate missing_before '/(h11 /d' "$unreachable"
mutate wrong_position '/(h18 /s/(23 :/(22 :/g' "$unreachable"
mutate wrong_size '/(h18 /s/(8 :/(9 :/g' "$unreachable"
mutate no_store '/(h18 /d' "$unreachable"
mutate other_word '/(h19 /s/sf_word/sf_other/' "$unreachable"
mutate no_word '/(h19 /d' "$limits"
mutate wrong_field '/x0_parsed.f_size/s/67109001 :/67109000 :/' "$limits"
mutate missing_guard '/(h25 /d' "$limits"
mutate stale_size '/(h28 /d' "$limits"
mutate equally_large '/(h33 /s/67109000 :/67109001 :/g' "$limits"
mutate substituted_word '/(h38 /s/sf_word/sf_other/g' "$limits"
mutate missed_flags '/(h42 /s/39 :/38 :/' "$limits"
mutate restored_field '/(h45 /s/255 :/2 :/' "$limits"
mutate wrong_target '/(h45 /s/x0_edited/x0_prior/' "$limits"
mutate outside_byte '/(h45 /s/255 :/256 :/' "$limits"
mutate captured 's/b0_h/x0_parsed/g' "$limits"
bad_model() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$3"
    defs=$base
}
bad_model changed_region 's/b4_i < x0_at/b4_i ≤ x0_at/' "$unreachable"
bad_model changed_flag 's/get x0_data (39/get x0_data (38/' "$limits"
bad_model other_metadata 's/sf_bounded_metadata x0_data/sf_other x0_data/' "$unreachable"
bad_model wrong_upper 's/x0_schema (67108864/x0_schema (134217728/' "$limits"
bad_model added_field '/f_size : Int/p' "$limits"
bad_model new_magic 's/get x0_data (0 : Int)/get x0_data (23 : Int)/' "$unreachable"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Streaming length limits controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 5e5f9e88237882d3a48f9fc1d0490d584390d3c43c25f1a257cfe2be7beaa788 ]
    grep -q '^total 2804 .* streaming 2 open 84$' "$tmp/out"
    echo 'Matched the ordered list of 84 open Norito statements.'
fi
