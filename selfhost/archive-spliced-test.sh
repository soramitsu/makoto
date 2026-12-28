#!/bin/sh
# Check conditional composition of a variable-width header and its payload.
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
    "$derive" archive-coverage-v116 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* spliced 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

structure m_string.T_Store where
  f_bytes : List Int
  f_used : Int
deriving DecidableEq

def m_string.sf_clear : MakotoPkg.m_string.T_Store :=
  ({ f_bytes := List.replicate (65535 : Nat) (0 : Int), f_used := (0 : Int) } : MakotoPkg.m_string.T_Store)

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

end MakotoPkg
'
defs=$base
head="∀ (x0_data : List Int) (x0_start : Int) (x0_layout : MakotoPkg.m_coder.T_Layout) (x0_source : MakotoPkg.m_string.T_Store) (x0_used : Int) (x0_extent : Int) (x0_over : Bool) (x0_test : Bool) (x0_later : Bool) (x0_size : Int) (x0_code : Option Int) (x0_prefix : List Int) (x0_header : List Int) (x0_written : Option Int) (x0_offset : Int) (x0_content : List Int) (x0_full : List Int) (x0_end : Int) (x0_yes : Option Int) (x0_no : Option Int) (x0_after : List Int) (x0_answer : Option Int),
  (h4 : x0_used = x0_source.f_used) →
  (h5 : ((0 : Int) ≤ x0_used) ∧ (x0_used ≤ (18446744073709551615 : Int))) →
  (h14 : x0_extent = (Makoto.Seq.len x0_source.f_bytes)) →
  (h16 : x0_over = (decide (x0_used > x0_extent))) →"
body="  (h48 : x0_size = x0_used) →
  (h51 : ((0 : Int) ≤ (Makoto.Seq.len x0_prefix)) ∧ (((Makoto.Seq.len x0_prefix) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_prefix)) → (((0 : Int) ≤ (Makoto.Seq.get x0_prefix w0)) ∧ ((Makoto.Seq.get x0_prefix w0) ≤ (255 : Int))))))) →
  (h53 : match x0_code with | some b0_k => (((MakotoPkg.m_coder.sf_wrote x0_data x0_prefix x0_start b0_k) ∧ (b0_k = (x0_start + (if x0_layout = MakotoPkg.m_coder.T_Layout.v_Fixed then (8 : Int) else (MakotoPkg.m_coder.sf_groups x0_size))))) ∧ (MakotoPkg.m_coder.sf_prefix x0_prefix x0_start b0_k (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) x0_size)) | none => ((x0_prefix = x0_data) ∧ ((x0_start + (if x0_layout = MakotoPkg.m_coder.T_Layout.v_Fixed then (8 : Int) else (MakotoPkg.m_coder.sf_groups x0_size))) > (Makoto.Seq.len x0_prefix)))) →
  (h54 : x0_header = x0_prefix) →
  (h56 : x0_written = x0_code) →
  (h59 : ((Option.isSome x0_written) = true) → (x0_written = (some x0_offset))) →
  (h61 : ((Option.isSome x0_written) = true) → (((0 : Int) ≤ (Makoto.Seq.len x0_content)) ∧ (((Makoto.Seq.len x0_content) ≤ (67108864 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_content)) → (((0 : Int) ≤ (Makoto.Seq.get x0_content w0)) ∧ ((Makoto.Seq.get x0_content w0) ≤ (255 : Int)))))))) →
  (h63 : ((Option.isSome x0_written) = true) → ((Makoto.Seq.subrange x0_content x0_offset (x0_offset + x0_used)) = (Makoto.Seq.subrange x0_source.f_bytes (0 : Int) x0_used))) →
  (h64 : ((Option.isSome x0_written) = true) → (MakotoPkg.m_coder.sf_wrote x0_header x0_content x0_offset (x0_offset + x0_used))) →
  (h65 : ((Option.isSome x0_written) = true) → (x0_full = x0_content)) →
  (h66 : ((Option.isSome x0_written) = true) → (x0_end = (x0_offset + x0_used))) →
  (h68 : ((Option.isSome x0_written) = true) → (x0_yes = (some x0_end))) →
  (h70 : ((Option.isSome x0_written) = false) → (x0_no = (none : Option Int))) →
  (h72 : ((Option.isSome x0_written) = true) → (x0_after = x0_full)) →
  (h73 : ((Option.isSome x0_written) = false) → (x0_after = x0_header)) →
  (h74 : ((Option.isSome x0_written) = true) → (x0_answer = x0_yes)) →
  (h75 : ((Option.isSome x0_written) = false) → (x0_answer = x0_no)) →
  match x0_answer with | some b0_k => (((((((x0_start < b0_k) ∧ (b0_k ≤ (Makoto.Seq.len x0_after))) ∧ (x0_source.f_used < (b0_k - x0_start))) ∧ (x0_source.f_used ≤ (Makoto.Seq.len x0_source.f_bytes))) ∧ (MakotoPkg.m_coder.sf_wrote x0_data x0_after x0_start b0_k)) ∧ (MakotoPkg.m_coder.sf_prefix x0_after x0_start (b0_k - x0_source.f_used) (Makoto.toBool (x0_layout ≠ MakotoPkg.m_coder.T_Layout.v_Fixed)) x0_source.f_used)) ∧ ((Makoto.Seq.subrange x0_after (b0_k - x0_source.f_used) b0_k) = (Makoto.Seq.subrange x0_source.f_bytes (0 : Int) x0_source.f_used))) | none => ((x0_after = x0_data) ∧ ((x0_source.f_used > (Makoto.Seq.len x0_source.f_bytes)) ∨ (((x0_start + (if x0_layout = MakotoPkg.m_coder.T_Layout.v_Fixed then (8 : Int) else (MakotoPkg.m_coder.sf_groups x0_source.f_used))) + x0_source.f_used) > (Makoto.Seq.len x0_after))))"
direct="$head
  (h17 : x0_over = false) →
$body"
carried="$head
  (h17 : (x0_over = true) → (x0_test = true)) →
  (h18 : (x0_over = true) → (x0_later = x0_test)) →
  (h19 : x0_later = false) →
$body"
claim 0 direct "$direct"
claim 0 carried "$carried"
mutate() {
    changed=$(printf '%s\n' "$3" | sed "$2")
    [ "$changed" != "$3" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate absent_exit '/(h19 /d' "$carried"
mutate weak_guard '/(h18 /s/over = true/over = false/' "$carried"
mutate width '/(h16 /s/used >/used </' "$direct"
mutate unknown_sign '/(h5 /d' "$direct"
mutate hidden_length '/(h4 /d' "$direct"
mutate wrong_source '/(h48 /s/x0_used/x0_start/' "$direct"
mutate unknown_domain '/(h51 /d' "$direct"
mutate missing_header '/(h54 /d' "$direct"
mutate wrong_branch '/(h61 /s/true/false/' "$carried"
mutate content '/(h63 /s/(0 : Int)/(1 : Int)/' "$direct"
mutate gap '/(h64 /s/x0_offset/x0_start/' "$carried"
mutate omitted_frame '/(h64 /d' "$direct"
mutate truncated '/(h66 /s/x0_used/x0_start/' "$direct"
mutate none '/(h70 /d' "$direct"
mutate other_result '/(h74 /s/x0_yes/x0_no/' "$carried"
mutate retained '/(h73 /s/x0_header/x0_content/' "$direct"
mutate cutoff '/(h53 /s/ > / ≥ /' "$direct"
mutate layout '/(h53 /s/Fixed/Dense/g' "$direct"
mutate tag '/(h53 /s/≠/=/' "$direct"
mutate capture 's/b0_k/x0_offset/g' "$direct"
mutate bad_goal '/^  match /s/f_used </f_used >/' "$direct"
bad_model() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$3"
    defs=$base
}
bad_model radix 's/128 : Int/129 : Int/' "$direct"
bad_model le_width 's/256 : Int/255 : Int/' "$direct"
bad_model changed_frame 's/b4_i ≥/b4_i </' "$direct"
bad_model missing_field '/f_bytes : List Int/d' "$direct"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Adjacent text writes controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 5c1a8bdfac82f1adadbf3a2367f364afc0906c7ff2d6ba2e83743cf7063b0388 ]
    grep -q '^total 2804 .* spliced 1 open 71$' "$tmp/out"
    echo 'Matched the ordered list of 71 open Norito statements.'
fi
