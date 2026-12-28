#!/bin/sh
# Validate an absent option under the empty-payload guard.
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
    "$derive" archive-coverage-v122 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* flagged 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

inductive m_coder.T_Layout where
  | v_Fixed | v_Compact | v_Dense
deriving DecidableEq

def m_coder.sf_groups (x0_value : Int) : Int :=
  if g0 : x0_value ≥ (0 : Int) then (if c1 : x0_value < (128 : Int) then (1 : Int) else ((1 : Int) + (MakotoPkg.m_coder.sf_groups (x0_value / (128 : Int))))) else (0 : Int)
termination_by (x0_value + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_var_bytes (x0_data : List Int) (x0_at : Int) (x0_value : Int) : Prop :=
  @dite Prop ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ (x0_value ≥ (0 : Int))) (Classical.propDecidable _) (fun g0 => @dite Prop (let b0_chain : Int := (0 : Int); let b1_chain : Int := x0_at; let b2_chain : Int := Makoto.Seq.len x0_data; if c2 : b0_chain ≤ b1_chain then (b1_chain < b2_chain) else False) (Classical.propDecidable _) (fun c1 => if c3 : x0_value < (128 : Int) then ((Makoto.Seq.get x0_data x0_at) = x0_value) else (if c4 : (Makoto.Seq.get x0_data x0_at) = ((128 : Int) + (x0_value % (128 : Int))) then (MakotoPkg.m_coder.sf_var_bytes x0_data (x0_at + (1 : Int)) (x0_value / (128 : Int))) else False)) (fun c1 => False)) (fun g0 => False)
termination_by (x0_value + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_le_value (x0_data : List Int) (x0_at : Int) (x0_width : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_width)) ∧ ((x0_at + x0_width) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_width = (0 : Int) then (0 : Int) else ((Makoto.Seq.get x0_data x0_at) + ((256 : Int) * (MakotoPkg.m_coder.sf_le_value x0_data (x0_at + (1 : Int)) (x0_width - (1 : Int)))))) (fun g0 => (0 : Int))
termination_by (x0_width + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_prefix (x0_data : List Int) (x0_at : Int) (x0_next : Int) (x0_compact : Bool) (x0_value : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at < x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_data)))) ∧ (x0_value ≥ (0 : Int))) ∧ (((x0_compact = true) → ((x0_next = (x0_at + (MakotoPkg.m_coder.sf_groups x0_value))) ∧ (MakotoPkg.m_coder.sf_var_bytes x0_data x0_at x0_value))) ∧ ((¬(x0_compact = true)) → ((x0_next = (x0_at + (8 : Int))) ∧ ((MakotoPkg.m_coder.sf_le_value x0_data x0_at (8 : Int)) = x0_value))))

def m_coder.sf_wrote (x0_before : List Int) (x0_after : List Int) (x0_at : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_at) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

def m_coder.sf_field_size (x0_compact : Bool) (x0_size : Int) : Int :=
  x0_size + (if x0_compact = true then (MakotoPkg.m_coder.sf_groups x0_size) else (8 : Int))

def m_coder.sf_bytes_after_prefix (x0_data : List Int) (x0_at : Int) (x0_end : Int) (x0_compact : Bool) (x0_bytes : List Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ (x0_end - (Makoto.Seq.len x0_bytes))) ∧ (((x0_end - (Makoto.Seq.len x0_bytes)) ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data))))) ∧ (MakotoPkg.m_coder.sf_prefix x0_data x0_at (x0_end - (Makoto.Seq.len x0_bytes)) x0_compact (Makoto.Seq.len x0_bytes))) ∧ ((Makoto.Seq.subrange x0_data (x0_end - (Makoto.Seq.len x0_bytes)) x0_end) = x0_bytes)

end MakotoPkg
'
defs=$base
absent="∀ (x0_original : List Int) (x0_offset : Int) (x0_mode : MakotoPkg.m_coder.T_Layout) (x0_has : Bool) (x0_data : List Int) (x0_size : Int) (x0_guard : Bool) (x0_outcome : Option Int) (x0_buffer : List Int) (x0_dest : List Int) (x0_answer : Option Int),
  (h4 : x0_has = false) →
  (h5 : x0_size = (Makoto.Seq.len x0_data)) →
  (h7 : x0_guard = (decide (x0_size ≠ (0 : Int)))) →
  (h8 : x0_guard = false) →
  (h12 : match x0_outcome with | some b0_end => (((MakotoPkg.m_coder.sf_wrote x0_original x0_buffer x0_offset b0_end) ∧ (b0_end = (x0_offset + (1 : Int)))) ∧ ((Makoto.Seq.get x0_buffer x0_offset) = (if false = true then (1 : Int) else (0 : Int)))) | none => ((x0_buffer = x0_original) ∧ (x0_offset ≥ (Makoto.Seq.len x0_buffer)))) →
  (h13 : x0_dest = x0_buffer) →
  (h14 : x0_answer = x0_outcome) →
  match x0_answer with | some b0_end => ((((MakotoPkg.m_coder.sf_wrote x0_original x0_dest x0_offset b0_end) ∧ (x0_offset < b0_end)) ∧ ((Makoto.Seq.get x0_dest x0_offset) = (if x0_has = true then (1 : Int) else (0 : Int)))) ∧ (((x0_has = true) → (MakotoPkg.m_coder.sf_bytes_after_prefix x0_dest (x0_offset + (1 : Int)) b0_end (Makoto.toBool (x0_mode ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) x0_data)) ∧ ((¬(x0_has = true)) → (((Makoto.Seq.len x0_data) = (0 : Int)) ∧ (b0_end = (x0_offset + (1 : Int))))))) | none => ((x0_dest = x0_original) ∧ (((x0_has = true) → (((x0_offset + (1 : Int)) + (MakotoPkg.m_coder.sf_field_size (Makoto.toBool (x0_mode ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) (Makoto.Seq.len x0_data))) > (Makoto.Seq.len x0_dest))) ∧ ((¬(x0_has = true)) → (((Makoto.Seq.len x0_data) ≠ (0 : Int)) ∨ (x0_offset ≥ (Makoto.Seq.len x0_dest))))))"
claim 0 absent "$absent"
mutate() {
    changed=$(printf '%s\n' "$absent" | sed "$2")
    [ "$changed" != "$absent" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate unknown '/(h4 /d'
mutate present '/(h4 /s/false/true/'
mutate unlinked '/(h5 /s/x0_data/x0_original/'
mutate test '/(h7 /s/≠/=/'
mutate nonempty '/(h8 /s/false/true/'
mutate lost_frame '/(h12 /s/sf_wrote/sf_other/'
mutate wrong_size '/(h12 /s/1 : Int/2 : Int/'
mutate one '/(h12 /s/false = true/true = true/'
mutate other_index '/(h12 /s/x0_buffer x0_offset)/x0_buffer x0_size)/'
mutate unchanged '/(h12 /s/x0_buffer = x0_original/x0_buffer = x0_buffer/'
mutate boundary '/(h12 /s/ ≥ / < /'
mutate wrong_buffer '/(h13 /d'
mutate answer '/(h14 /d'
mutate condition '/^  match /s/x0_has = true/x0_has = false/g'
mutate wrong_tag '/^  match /s/else (0/else (1/'
mutate captured 's/b0_end/x0_offset/g'
bad_model() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$absent"
    defs=$base
}
bad_model layout 's/| v_Dense/| v_New/'
bad_model frame 's/b4_i ≥/b4_i </'
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Optional tag controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 3abdc4bb7fd01c7c8813318641dc7141891ff3e8e495f582be5527a6366611d2 ]
    grep -q '^total 2804 .* flagged 1 open 63$' "$tmp/out"
    echo 'Matched the ordered list of 63 open Norito statements.'
fi
