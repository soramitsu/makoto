#!/bin/sh
# Check disjoint frame writes, digit spans and the whole copied interval.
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
    "$derive" archive-coverage-v77 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* sealed 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

inductive m_codec.T_Tag where
  | v_Fixed | v_Compact | v_Dense
deriving DecidableEq
instance : Inhabited MakotoPkg.m_codec.T_Tag := ⟨MakotoPkg.m_codec.T_Tag.v_Fixed⟩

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

def m_codec.sf_offset (x0_layout : MakotoPkg.m_codec.T_Tag) (x0_alignment : Int) : Int :=
  x0_alignment

def m_codec.sf_step (x0_a : Int) (x0_b : Int) : Int :=
  x0_a + x0_b

def m_codec.sf_padded (x0_data : List Int) (x0_start : Int) : Prop :=
  (((40 : Int) ≤ x0_start) ∧ (x0_start ≤ (Makoto.Seq.len x0_data))) ∧ (∀ b3_i : Int, (((40 : Int) ≤ b3_i) ∧ (b3_i < x0_start)) → ((Makoto.Seq.get x0_data b3_i) = (0 : Int)))

def m_codec.sf_checksum (x0_data : List Int) (x0_start : Int) (x0_end : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ (((0 : Int) ≤ x0_start) ∧ ((x0_start ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data))))) (Classical.propDecidable _) (fun g0 => if c1 : x0_end = x0_start then (0 : Int) else (MakotoPkg.m_codec.sf_step (MakotoPkg.m_codec.sf_checksum x0_data x0_start (x0_end - (1 : Int))) (Makoto.Seq.get x0_data (x0_end - (1 : Int))))) (fun g0 => (0 : Int))
termination_by ((x0_end - x0_start) + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_codec.sf_fits (x0_cap : Int) (x0_schema_len : Int) (x0_start : Int) (x0_used : Int) : Prop :=
  ((x0_schema_len = (16 : Int)) ∧ (((40 : Int) ≤ x0_start) ∧ ((x0_start ≤ x0_used) ∧ (x0_used ≤ x0_cap)))) ∧ ((x0_used - x0_start) ≤ (67108864 : Int))

def m_codec.sf_wrote (x0_before : List Int) (x0_after : List Int) (x0_at : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_at) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

def m_codec.sf_valid (x0_data : List Int) (x0_used : Int) (x0_schema : List Int) (x0_alignment : Int) : Prop :=
  ((((x0_used < (40 : Int)) ∨ (x0_used > (Makoto.Seq.len x0_data))) ∨ (¬(MakotoPkg.m_codec.sf_metadata x0_data x0_schema))) → False) ∧ ((¬(((x0_used < (40 : Int)) ∨ (x0_used > (Makoto.Seq.len x0_data))) ∨ (¬(MakotoPkg.m_codec.sf_metadata x0_data x0_schema)))) → ((((((40 : Int) ≤ (MakotoPkg.m_codec.sf_offset (MakotoPkg.m_codec.sf_declared x0_data) x0_alignment)) ∧ ((MakotoPkg.m_codec.sf_offset (MakotoPkg.m_codec.sf_declared x0_data) x0_alignment) ≤ x0_used)) ∧ ((MakotoPkg.m_codec.sf_word x0_data (23 : Int) (8 : Int)) = (x0_used - (MakotoPkg.m_codec.sf_offset (MakotoPkg.m_codec.sf_declared x0_data) x0_alignment)))) ∧ (MakotoPkg.m_codec.sf_padded x0_data (MakotoPkg.m_codec.sf_offset (MakotoPkg.m_codec.sf_declared x0_data) x0_alignment))) ∧ ((MakotoPkg.m_codec.sf_word x0_data (31 : Int) (8 : Int)) = (MakotoPkg.m_codec.sf_checksum x0_data (MakotoPkg.m_codec.sf_offset (MakotoPkg.m_codec.sf_declared x0_data) x0_alignment) x0_used))))

end MakotoPkg
'
defs=$base
vars='∀ (x0_align : Int) (x0_sum : Int) (x0_end : Int) (x0_size : Int) (x0_progress : Int) (x0_begin : Int) (x0_before : List Int) (x0_stored : List Int) (x0_final : List Int) (x0_header : List Int) (x0_initial : List Int) (x0_bytes : List Int) (x0_key : List Int) (x0_answer : Option Int) (x0_tag : MakotoPkg.m_codec.T_Tag),'
pre='  (h1 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_header)) → (((0 : Int) ≤ (Makoto.Seq.get x0_header w0)) ∧ ((Makoto.Seq.get x0_header w0) ≤ (255 : Int))))) →
  (h2 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_stored)) → (((0 : Int) ≤ (Makoto.Seq.get x0_stored w0)) ∧ ((Makoto.Seq.get x0_stored w0) ≤ (255 : Int))))) →
  (h3 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_initial)) → (((0 : Int) ≤ (Makoto.Seq.get x0_initial w0)) ∧ ((Makoto.Seq.get x0_initial w0) ≤ (255 : Int))))) →
  (h4 : x0_begin = (MakotoPkg.m_codec.sf_offset x0_tag x0_align)) →
  (h5 : (40 : Int) ≤ x0_begin) →
  (h6 : (Makoto.Seq.len x0_key) = (16 : Int)) →
  (h7 : MakotoPkg.m_codec.sf_wrote x0_before x0_stored (31 : Int) ((31 : Int) + (8 : Int))) →
  (h8 : (MakotoPkg.m_codec.sf_word x0_stored (31 : Int) (8 : Int)) = x0_sum) →
  (h9 : x0_final = x0_stored) →
  (h10 : x0_answer = (some x0_end)) →
  (h11 : ∀ b1_idx : Int, (((0 : Int) ≤ b1_idx) ∧ (b1_idx < (8 : Int))) → ((Makoto.Seq.get x0_header ((23 : Int) + b1_idx)) = ((x0_size / (Makoto.pow2 (b1_idx * (8 : Int)))) % (256 : Int)))) →
  (h12 : ∀ b2_idx : Int, (((0 : Int) ≤ b2_idx) ∧ (b2_idx < (8 : Int))) → ((Makoto.Seq.get x0_stored ((31 : Int) + b2_idx)) = ((x0_sum / (Makoto.pow2 (b2_idx * (8 : Int)))) % (256 : Int)))) →
  (h13 : x0_begin ≤ x0_end) →
  (h14 : x0_end ≤ (Makoto.Seq.len x0_initial)) →
  (h15 : x0_before = x0_header) →
  (h16 : MakotoPkg.m_codec.sf_wrote x0_initial x0_header (0 : Int) x0_begin) →
  (h17 : x0_size = (x0_end - x0_begin)) →
  (h18 : (MakotoPkg.m_codec.sf_metadata x0_header x0_key) ∧ ((MakotoPkg.m_codec.sf_declared x0_header) = x0_tag)) →
  (h19 : ((MakotoPkg.m_codec.sf_word x0_header (23 : Int) (8 : Int)) = x0_size) ∧ (MakotoPkg.m_codec.sf_padded x0_header x0_begin)) →
  (h20 : x0_sum = (MakotoPkg.m_codec.sf_checksum x0_initial x0_begin x0_end)) →'
sealed="$vars
$pre
  match x0_answer with | some b0_count => ((((((b0_count = x0_end) ∧ (((40 : Int) ≤ b0_count) ∧ (b0_count ≤ (Makoto.Seq.len x0_final)))) ∧ ((Makoto.Seq.len x0_key) = (16 : Int))) ∧ (MakotoPkg.m_codec.sf_valid x0_final b0_count x0_key x0_align)) ∧ ((MakotoPkg.m_codec.sf_declared x0_final) = x0_tag)) ∧ (MakotoPkg.m_codec.sf_wrote x0_initial x0_final (0 : Int) (MakotoPkg.m_codec.sf_offset x0_tag x0_align))) | none => ((x0_final = x0_initial) ∧ (¬(MakotoPkg.m_codec.sf_fits (Makoto.Seq.len x0_final) (Makoto.Seq.len x0_key) (MakotoPkg.m_codec.sf_offset x0_tag x0_align) x0_end)))"
digits="$vars
$pre
  match x0_answer with | some b0_count => (((((40 : Int) ≤ (MakotoPkg.m_codec.sf_offset x0_tag x0_align)) ∧ (((MakotoPkg.m_codec.sf_offset x0_tag x0_align) ≤ b0_count) ∧ (b0_count ≤ (Makoto.Seq.len x0_final)))) ∧ (∀ b6_idx : Int, (((0 : Int) ≤ b6_idx) ∧ (b6_idx < (8 : Int))) → ((Makoto.Seq.get x0_final ((23 : Int) + b6_idx)) = (((b0_count - (MakotoPkg.m_codec.sf_offset x0_tag x0_align)) / (Makoto.pow2 (b6_idx * (8 : Int)))) % (256 : Int))))) ∧ (∀ b7_idx : Int, (((0 : Int) ≤ b7_idx) ∧ (b7_idx < (8 : Int))) → ((Makoto.Seq.get x0_final ((31 : Int) + b7_idx)) = (((MakotoPkg.m_codec.sf_checksum x0_initial (MakotoPkg.m_codec.sf_offset x0_tag x0_align) b0_count) / (Makoto.pow2 (b7_idx * (8 : Int)))) % (256 : Int))))) | none => True"
copied="$vars
  (h1 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_header)) → (((0 : Int) ≤ (Makoto.Seq.get x0_header w0)) ∧ ((Makoto.Seq.get x0_header w0) ≤ (255 : Int))))) →
  (h2 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_stored)) → (((0 : Int) ≤ (Makoto.Seq.get x0_stored w0)) ∧ ((Makoto.Seq.get x0_stored w0) ≤ (255 : Int))))) →
  (h3 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_initial)) → (((0 : Int) ≤ (Makoto.Seq.get x0_initial w0)) ∧ ((Makoto.Seq.get x0_initial w0) ≤ (255 : Int))))) →
  (h4 : x0_begin = (MakotoPkg.m_codec.sf_offset x0_tag x0_align)) →
  (h5 : (40 : Int) ≤ x0_begin) →
  (h6 : (Makoto.Seq.len x0_key) = (16 : Int)) →
  (h7 : MakotoPkg.m_codec.sf_wrote x0_header x0_stored (31 : Int) ((31 : Int) + (8 : Int))) →
  (h8 : (MakotoPkg.m_codec.sf_word x0_stored (31 : Int) (8 : Int)) = x0_sum) →
  (h9 : x0_final = x0_stored) →
  (h10 : x0_answer = (some x0_end)) →
  (h11 : ∀ b1_idx : Int, (((0 : Int) ≤ b1_idx) ∧ (b1_idx < (8 : Int))) → ((Makoto.Seq.get x0_header ((23 : Int) + b1_idx)) = ((x0_size / (Makoto.pow2 (b1_idx * (8 : Int)))) % (256 : Int)))) →
  (h12 : ∀ b2_idx : Int, (((0 : Int) ≤ b2_idx) ∧ (b2_idx < (8 : Int))) → ((Makoto.Seq.get x0_stored ((31 : Int) + b2_idx)) = ((x0_sum / (Makoto.pow2 (b2_idx * (8 : Int)))) % (256 : Int)))) →
  (h13 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_bytes)) → (((0 : Int) ≤ (Makoto.Seq.get x0_bytes w0)) ∧ ((Makoto.Seq.get x0_bytes w0) ≤ (255 : Int))))) →
  (h14 : x0_end = (x0_begin + x0_size)) →
  (h15 : ∀ b3_idx : Int, (((0 : Int) ≤ b3_idx) ∧ (b3_idx < x0_progress)) → ((Makoto.Seq.get x0_header (x0_begin + b3_idx)) = (Makoto.Seq.get x0_bytes b3_idx))) →
  (h16 : ∀ b4_idx : Int, (((x0_begin + x0_size) ≤ b4_idx) ∧ (b4_idx < (Makoto.Seq.len x0_header))) → ((Makoto.Seq.get x0_header b4_idx) = (Makoto.Seq.get x0_initial b4_idx))) →
  (h17 : ((MakotoPkg.m_codec.sf_metadata x0_header x0_key) ∧ ((MakotoPkg.m_codec.sf_declared x0_header) = x0_tag)) ∧ ((MakotoPkg.m_codec.sf_word x0_header (23 : Int) (8 : Int)) = x0_size)) →
  (h18 : MakotoPkg.m_codec.sf_padded x0_header x0_begin) →
  (h19 : x0_sum = (MakotoPkg.m_codec.sf_checksum x0_bytes (0 : Int) x0_size)) →
  (h20 : (0 : Int) ≤ x0_size) →
  (h21 : (x0_begin + x0_size) ≤ (Makoto.Seq.len x0_header)) →
  (h22 : x0_size ≤ (Makoto.Seq.len x0_bytes)) →
  (h23 : x0_size ≤ (67108864 : Int)) →
  (h24 : x0_size ≤ x0_progress) →
  (h25 : (Makoto.Seq.len x0_initial) = (Makoto.Seq.len x0_header)) →
  match x0_answer with | some b0_count => ((((((((((((((40 : Int) + x0_size) ≤ b0_count) ∧ (b0_count ≤ (Makoto.Seq.len x0_final))) ∧ ((Makoto.Seq.len x0_key) = (16 : Int))) ∧ (x0_size ≤ (Makoto.Seq.len x0_bytes))) ∧ (x0_size ≤ (67108864 : Int))) ∧ (b0_count = ((MakotoPkg.m_codec.sf_offset x0_tag x0_align) + x0_size))) ∧ (MakotoPkg.m_codec.sf_valid x0_final b0_count x0_key x0_align)) ∧ ((MakotoPkg.m_codec.sf_declared x0_final) = x0_tag)) ∧ (MakotoPkg.m_codec.sf_wrote x0_initial x0_final (0 : Int) b0_count)) ∧ (∀ b5_idx : Int, (((0 : Int) ≤ b5_idx) ∧ (b5_idx < x0_size)) → ((Makoto.Seq.get x0_final ((MakotoPkg.m_codec.sf_offset x0_tag x0_align) + b5_idx)) = (Makoto.Seq.get x0_bytes b5_idx)))) ∧ (∀ b6_idx : Int, (((0 : Int) ≤ b6_idx) ∧ (b6_idx < (8 : Int))) → ((Makoto.Seq.get x0_final ((23 : Int) + b6_idx)) = ((x0_size / (Makoto.pow2 (b6_idx * (8 : Int)))) % (256 : Int))))) ∧ (∀ b7_idx : Int, (((0 : Int) ≤ b7_idx) ∧ (b7_idx < (8 : Int))) → ((Makoto.Seq.get x0_final ((31 : Int) + b7_idx)) = (((MakotoPkg.m_codec.sf_checksum x0_bytes (0 : Int) x0_size) / (Makoto.pow2 (b7_idx * (8 : Int)))) % (256 : Int))))) | none => ((x0_final = x0_initial) ∧ ((x0_size > (Makoto.Seq.len x0_bytes)) ∨ (¬(MakotoPkg.m_codec.sf_fits (Makoto.Seq.len x0_final) (Makoto.Seq.len x0_key) (MakotoPkg.m_codec.sf_offset x0_tag x0_align) ((MakotoPkg.m_codec.sf_offset x0_tag x0_align) + x0_size)))))"
claim 0 sealed "$sealed"
claim 0 digits "$digits"
claim 0 copied "$copied"
reject() {
    mutated=$(printf '%s' "$2" | sed "$3")
    [ "$mutated" != "$2" ] || exit 1
    claim 3 "$1" "$mutated"
}
reject no_return "$sealed" '/(h10 :/d'
reject wrong_return "$sealed" '/(h10 :/s/x0_end/x0_begin/'
reject wrong_alias "$sealed" '/(h9 :/s/x0_stored/x0_header/'
reject wrong_arm "$sealed" '/match /s/x0_end/x0_begin/'
reject wrong_domain "$sealed" '/(h1 :/s/255/256/'
reject no_storage_bytes "$sealed" '/(h2 :/d'
reject no_input_bytes "$sealed" '/(h3 :/d'
reject changed_offset "$sealed" '/(h4 :/s/x0_align/x0_sum/'
reject byte_39 "$sealed" '/(h5 :/s/40/39/'
reject no_schema "$sealed" '/(h6 :/d'
reject overwrite_size "$sealed" '/(h7 :/s/31/30/'
reject no_word "$sealed" '/(h8 :/d'
reject negative_size "$sealed" '/(h13 :/d'
reject unbounded "$sealed" '/(h14 :/d'
reject no_before "$sealed" '/(h15 :/d'
reject no_header_frame "$sealed" '/(h16 :/d'
reject bad_difference "$sealed" '/(h17 :/s/ - / + /'
reject other_layout "$sealed" '/(h18 :/d'
reject wrong_pad "$sealed" '/(h19 :/s/x0_begin/x0_end/'
reject changed_source "$sealed" '/(h20 :/s/x0_initial/x0_header/'
reject short_size "$digits" '/(h11 :/s/8 : Int/7 : Int/'
reject missing_sum "$digits" '/(h12 :/d'
reject changed_step "$digits" '/match /s/8 : Int/9 : Int/'
reject changed_range "$digits" '/match /s/256 : Int/128 : Int/'
reject captured "$digits" '/match /s/b6_idx/b0_count/g'
reject no_payload_bytes "$copied" '/(h13 :/d'
reject wrong_end "$copied" '/(h14 :/s/ + / - /'
reject wrong_prefix "$copied" '/(h15 :/s/x0_bytes/x0_initial/'
reject wrong_tail "$copied" '/(h16 :/s/x0_initial/x0_bytes/'
reject changed_data "$copied" '/(h19 :/s/0 : Int/1 : Int/'
reject allow_negative "$copied" '/(h20 :/d'
reject no_room "$copied" '/(h21 :/d'
reject no_bytes "$copied" '/(h22 :/d'
reject no_limit "$copied" '/(h23 :/d'
reject incomplete "$copied" '/(h24 :/d'
reject changed_length "$copied" '/(h25 :/d'
bad_model() {
    defs=$(printf '%s' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$sealed"
    claim 3 "$1" "$copied"
    defs=$base
}
bad_model different_magic '/78 : Int/s/(0 : Int)/(31 : Int)/'
bad_model hidden_read '/then MakotoPkg/s/(39 : Int)/(38 : Int)/'
bad_model width '/let b3_last/s/(8 : Int)/(7 : Int)/'
bad_model padding '/∀ b3_i/s/40 : Int/31 : Int/g'
bad_model fold_start '/sf_step (MakotoPkg/s/sf_checksum x0_data x0_start/sf_checksum x0_data x0_end/'
bad_model fold_byte '/sf_step (MakotoPkg/s/Seq.get x0_data (x0_end/Seq.get x0_data (x0_start/'
bad_model validator '/x0_used < (40 : Int)/s/31 : Int/30 : Int/'
bad_model no_effect '/x0_before/s/x0_next)/x0_at)/'
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Frame seal controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 4e86b7b8e008da95834a930283122a281d12135f98ef8c412957ecd99a4bf834 ]
    grep -q '^total 2804 .* sealed 3 open 178$' "$tmp/out"
    echo 'Matched the ordered list of 178 open Norito statements.'
fi
