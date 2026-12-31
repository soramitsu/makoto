#!/bin/sh
# Check the composed prefix, exact span and failure inequality.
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
    "$derive" archive-coverage-v120 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* joined 1 open 0$' "$tmp/out"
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
join="∀ (x0_before : List Int) (x0_offset : Int) (x0_compact : Bool) (x0_data : List Int) (x0_size : Int) (x0_count : Int) (x0_result : Option Int) (x0_prefix : List Int) (x0_initial : List Int) (x0_header : Option Int) (x0_start : Int) (x0_stored : List Int) (x0_copied : List Int) (x0_end : Int) (x0_success : Option Int) (x0_failure : Option Int) (x0_output : List Int) (x0_answer : Option Int),
  (h4 : x0_size = (Makoto.Seq.len x0_data)) →
  (h32 : x0_count = x0_size) →
  (h35 : ((0 : Int) ≤ (Makoto.Seq.len x0_prefix)) ∧ (((Makoto.Seq.len x0_prefix) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_prefix)) → (((0 : Int) ≤ (Makoto.Seq.get x0_prefix w0)) ∧ ((Makoto.Seq.get x0_prefix w0) ≤ (255 : Int))))))) →
  (h37 : match x0_result with | some b0_end => (((MakotoPkg.m_coder.sf_wrote x0_before x0_prefix x0_offset b0_end) ∧ (b0_end = (x0_offset + (if x0_compact = true then (MakotoPkg.m_coder.sf_groups x0_count) else (8 : Int))))) ∧ (MakotoPkg.m_coder.sf_prefix x0_prefix x0_offset b0_end x0_compact x0_count)) | none => ((x0_prefix = x0_before) ∧ ((x0_offset + (if x0_compact = true then (MakotoPkg.m_coder.sf_groups x0_count) else (8 : Int))) > (Makoto.Seq.len x0_prefix)))) →
  (h38 : x0_initial = x0_prefix) →
  (h40 : x0_header = x0_result) →
  (h43 : ((Option.isSome x0_header) = true) → (x0_header = (some x0_start))) →
  (h45 : ((Option.isSome x0_header) = true) → (((0 : Int) ≤ (Makoto.Seq.len x0_stored)) ∧ (((Makoto.Seq.len x0_stored) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_stored)) → (((0 : Int) ≤ (Makoto.Seq.get x0_stored w0)) ∧ ((Makoto.Seq.get x0_stored w0) ≤ (255 : Int)))))))) →
  (h47 : ((Option.isSome x0_header) = true) → (MakotoPkg.m_coder.sf_wrote x0_initial x0_stored x0_start (x0_start + (Makoto.Seq.len x0_data)))) →
  (h48 : ((Option.isSome x0_header) = true) → ((Makoto.Seq.subrange x0_stored x0_start (x0_start + (Makoto.Seq.len x0_data))) = x0_data)) →
  (h49 : ((Option.isSome x0_header) = true) → (x0_copied = x0_stored)) →
  (h50 : ((Option.isSome x0_header) = true) → (x0_end = (x0_start + x0_size))) →
  (h52 : ((Option.isSome x0_header) = true) → (x0_success = (some x0_end))) →
  (h54 : ((Option.isSome x0_header) = false) → (x0_failure = (none : Option Int))) →
  (h56 : ((Option.isSome x0_header) = true) → (x0_output = x0_copied)) →
  (h57 : ((Option.isSome x0_header) = false) → (x0_output = x0_initial)) →
  (h58 : ((Option.isSome x0_header) = true) → (x0_answer = x0_success)) →
  (h59 : ((Option.isSome x0_header) = false) → (x0_answer = x0_failure)) →
  match x0_answer with | some b0_end => ((MakotoPkg.m_coder.sf_wrote x0_before x0_output x0_offset b0_end) ∧ (MakotoPkg.m_coder.sf_bytes_after_prefix x0_output x0_offset b0_end x0_compact x0_data)) | none => ((x0_output = x0_before) ∧ ((x0_offset + (MakotoPkg.m_coder.sf_field_size x0_compact (Makoto.Seq.len x0_data))) > (Makoto.Seq.len x0_output)))"
claim 0 join "$join"
mutate() {
    changed=$(printf '%s\n' "$join" | sed "$2")
    [ "$changed" != "$join" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate wrong_size '/(h4 /s/x0_data/x0_before/'
mutate lost_size '/(h32 /d'
mutate missing_domain '/(h35 /d'
mutate non_strict '/(h37 /s/ > / ≥ /'
mutate other_tag '/(h37 /s/compact = true/compact = false/g'
mutate slipped '/(h38 /d'
mutate unlinked '/(h40 /d'
mutate missing_start '/(h43 /d'
mutate condition '/(h45 /s/true/false/'
mutate wrong_header '/(h47 /s/x0_initial/x0_before/'
mutate wrong_frame '/(h47 /s/x0_data/x0_before/'
mutate gap '/(h48 /s/x0_start/x0_offset/'
mutate changed '/(h48 /s/= x0_data/= x0_before/'
mutate shortened '/(h50 /s/x0_size/x0_offset/'
mutate failure '/(h54 /d'
mutate displaced '/(h57 /s/x0_initial/x0_stored/'
mutate wrong_option '/(h58 /s/x0_success/x0_failure/'
mutate capture 's/b0_end/x0_offset/g'
mutate other_result '/^  match /s/x0_data/x0_before/'
bad_model() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$join"
    defs=$base
}
bad_model changed_width 's/8 : Int/9 : Int/g'
bad_model radix 's/128 : Int/129 : Int/'
bad_model frame 's/b4_i ≥/b4_i </'
bad_model subrange 's/x0_end - /x0_end + /'
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Span composition controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 12ed7666e6f3c7d168040972f11ce042784b1f89fb2ae854d29dd04874489f60 ]
    grep -q '^total 2804 .* joined 1 open 65$' "$tmp/out"
    echo 'Matched the ordered list of 65 open Norito statements.'
fi
