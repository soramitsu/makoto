#!/bin/sh
# Check invalid character ranges, trailing bytes and distinct raw-byte semantics.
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
    "$derive" archive-coverage-v96 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* textual 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

inductive m_coder.T_Layout where
  | v_Fixed | v_Compact | v_Dense
deriving DecidableEq

structure m_coder.T_Number where
  f_value : Int
  f_next : Int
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

def m_coder.sf_low_groups (x0_data : List Int) (x0_at : Int) (x0_n : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_n)) ∧ ((x0_at + x0_n) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then (0 : Int) else (((Makoto.Seq.get x0_data x0_at) % (128 : Int)) + ((128 : Int) * (MakotoPkg.m_coder.sf_low_groups x0_data (x0_at + (1 : Int)) (x0_n - (1 : Int)))))) (fun g0 => (0 : Int))
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_accepts_prefix (x0_data : List Int) (x0_at : Int) (x0_end : Int) (x0_n : Int) (x0_compact : Bool) (x0_limit : Int) (x0_include_child : Bool) : Prop :=
  (((if x0_compact = true then (MakotoPkg.m_coder.sf_low_groups x0_data x0_at x0_n) else (MakotoPkg.m_coder.sf_le_value x0_data x0_at x0_n)) ≤ x0_limit) ∧ ((¬(x0_include_child = true)) ∨ (((x0_at + x0_n) + (if x0_compact = true then (MakotoPkg.m_coder.sf_low_groups x0_data x0_at x0_n) else (MakotoPkg.m_coder.sf_le_value x0_data x0_at x0_n))) ≤ x0_end))) ∧ (MakotoPkg.m_coder.sf_prefix x0_data x0_at (x0_at + x0_n) x0_compact (if x0_compact = true then (MakotoPkg.m_coder.sf_low_groups x0_data x0_at x0_n) else (MakotoPkg.m_coder.sf_le_value x0_data x0_at x0_n)))

def m_coder.sf_has_prefix (x0_data : List Int) (x0_at : Int) (x0_end : Int) (x0_compact : Bool) (x0_limit : Int) (x0_include_child : Bool) : Prop :=
  (((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data)))) ∧ (∃ b4_n : Int, (((1 : Int) ≤ b4_n) ∧ (b4_n < (11 : Int))) ∧ (((x0_at + b4_n) ≤ x0_end) ∧ (MakotoPkg.m_coder.sf_accepts_prefix x0_data x0_at x0_end b4_n x0_compact x0_limit x0_include_child)))

def m_coder.sf_wrote (x0_before : List Int) (x0_after : List Int) (x0_at : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_at) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

structure m_coder.T_Region where
  f_start : Int
  f_end : Int
deriving DecidableEq

def m_coder.sf_scan (x0_d : List Int) (x0_i : Int) (x0_j : Int) (x0_k : Int) : Prop :=
  False

def m_coder.sf_second_ok (x0_lead : Int) (x0_second : Int) : Prop :=
  (((¬((x0_lead = (224 : Int)) ∧ (x0_second < (160 : Int)))) ∧ (¬((x0_lead = (237 : Int)) ∧ (x0_second ≥ (160 : Int))))) ∧ (¬((x0_lead = (240 : Int)) ∧ (x0_second < (144 : Int))))) ∧ (¬((x0_lead = (244 : Int)) ∧ (x0_second ≥ (144 : Int))))

def m_coder.sf_trailing (x0_lead : Int) : Int :=
  if x0_lead < (224 : Int) then (1 : Int) else (if x0_lead < (240 : Int) then (2 : Int) else (3 : Int))

def m_coder.sf_walk (x0_data : List Int) (x0_at : Int) (x0_end : Int) : Prop :=
  @dite Prop ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ (((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data))))) (Classical.propDecidable _) (fun g0 => if c1 : x0_at = x0_end then True else (let b4_lead : Int := Makoto.Seq.get x0_data x0_at; if c2 : b4_lead < (128 : Int) then (MakotoPkg.m_coder.sf_walk x0_data (x0_at + (1 : Int)) x0_end) else (if c3 : (x0_end - x0_at) ≥ (16 : Int) then (MakotoPkg.m_coder.sf_scan x0_data x0_at x0_end (0 : Int)) else (@dite Prop (if c5 : b4_lead < (194 : Int) then True else (b4_lead > (244 : Int))) (Classical.propDecidable _) (fun c4 => False) (fun c4 => if c6 : (MakotoPkg.m_coder.sf_trailing (Makoto.Seq.get x0_data x0_at)) ≤ (0 : Int) then False else (let b5_stop : Int := (x0_at + (1 : Int)) + (MakotoPkg.m_coder.sf_trailing b4_lead); @dite Prop (@dite Prop (if c9 : b5_stop ≤ x0_end then (MakotoPkg.m_coder.sf_second_ok b4_lead (Makoto.Seq.get x0_data (x0_at + (1 : Int)))) else False) (Classical.propDecidable _) (fun c8 => let m0 : Int := x0_at + (1 : Int); let m1 : Int := b5_stop; ∀ b6_i : Int, if c10 : (m0 ≤ b6_i) ∧ (b6_i < m1) then (let b7_chain : Int := (128 : Int); let b8_chain : Int := Makoto.Seq.get x0_data b6_i; let b9_chain : Int := (191 : Int); if c11 : b7_chain ≤ b8_chain then (b8_chain ≤ b9_chain) else False) else True) (fun c8 => False)) (Classical.propDecidable _) (fun c7 => MakotoPkg.m_coder.sf_walk x0_data b5_stop x0_end) (fun c7 => False))))))) (fun g0 => False)
termination_by ((x0_end - x0_at) + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_coder.sf_accepts (x0_data : List Int) (x0_at : Int) (x0_end : Int) : Prop :=
  (((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data)))) ∧ (MakotoPkg.m_coder.sf_walk x0_data x0_at x0_end)

def m_coder.sf_text_at (x0_data : List Int) (x0_at : Int) (x0_end : Int) (x0_n : Int) (x0_compact : Bool) : Prop :=
  (MakotoPkg.m_coder.sf_accepts_prefix x0_data x0_at x0_end x0_n x0_compact (18446744073709551615 : Int) true) ∧ (MakotoPkg.m_coder.sf_accepts x0_data (x0_at + x0_n) ((x0_at + x0_n) + (if x0_compact = true then (MakotoPkg.m_coder.sf_low_groups x0_data x0_at x0_n) else (MakotoPkg.m_coder.sf_le_value x0_data x0_at x0_n))))

def m_coder.sf_field_size (x0_compact : Bool) (x0_size : Int) : Int :=
  x0_size + (if x0_compact = true then (MakotoPkg.m_coder.sf_groups x0_size) else (8 : Int))

def m_coder.sf_bytes_after_prefix (x0_data : List Int) (x0_at : Int) (x0_end : Int) (x0_compact : Bool) (x0_bytes : List Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ (x0_end - (Makoto.Seq.len x0_bytes))) ∧ (((x0_end - (Makoto.Seq.len x0_bytes)) ≤ x0_end) ∧ (x0_end ≤ (Makoto.Seq.len x0_data))))) ∧ (MakotoPkg.m_coder.sf_prefix x0_data x0_at (x0_end - (Makoto.Seq.len x0_bytes)) x0_compact (Makoto.Seq.len x0_bytes))) ∧ ((Makoto.Seq.subrange x0_data (x0_end - (Makoto.Seq.len x0_bytes)) x0_end) = x0_bytes)

end MakotoPkg
'
defs=$base
mod=MakotoPkg.m_coder
ty="$mod.T_Layout"
span="$mod.T_Region"
vars="∀ (x0_bad : List Int) (x0_before : List Int) (x0_after : List Int) (x0_prior : List Int) (x0_packet : List Int) (x0_layout : $ty) (x0_out : Option Int) (x0_raw : Option $span) (x0_text : Option $span),"
write="$vars
  (h1 : x0_bad = ([(244 : Int), (144 : Int), (128 : Int), (128 : Int)] : List Int)) →
  (h2 : x0_layout = $ty.v_Fixed) →
  (h3 : x0_prior = x0_before) →
  (h52 : match x0_out with | some b0_n => ((($mod.sf_wrote x0_before x0_after (1 : Int) b0_n) ∧ ($mod.sf_accepts x0_bad (0 : Int) (Makoto.Seq.len x0_bad))) ∧ ($mod.sf_bytes_after_prefix x0_after (1 : Int) b0_n (Makoto.toBool (x0_layout ≠ $mod.T_Layout.v_Fixed)) x0_bad)) | none => ((x0_after = x0_before) ∧ ((¬($mod.sf_accepts x0_bad (0 : Int) (Makoto.Seq.len x0_bad))) ∨ (((1 : Int) + ($mod.sf_field_size (Makoto.toBool (x0_layout ≠ $mod.T_Layout.v_Fixed)) (Makoto.Seq.len x0_bad))) > (Makoto.Seq.len x0_after))))) →
  (x0_out = (none : Option Int)) ∧ (x0_prior = x0_after)"
read="$vars
  (h1 : x0_packet = ([(2 : Int), (194 : Int), (255 : Int)] : List Int)) →
  (h2 : x0_layout = $ty.v_Dense) →
  (h62 : match x0_text with | some b0_s => ((((((0 : Int) < b0_s.f_start) ∧ ((b0_s.f_start ≤ b0_s.f_end) ∧ (b0_s.f_end ≤ (3 : Int)))) ∧ ((3 : Int) ≤ (Makoto.Seq.len x0_packet))) ∧ ($mod.sf_accepts x0_packet b0_s.f_start b0_s.f_end)) ∧ ($mod.sf_prefix x0_packet (0 : Int) b0_s.f_start (Makoto.toBool (x0_layout ≠ $mod.T_Layout.v_Fixed)) (b0_s.f_end - b0_s.f_start))) | none => (((3 : Int) > (Makoto.Seq.len x0_packet)) ∨ (¬(∃ b5_n : Int, (((1 : Int) ≤ b5_n) ∧ (b5_n < (11 : Int))) ∧ ((((0 : Int) + b5_n) ≤ (3 : Int)) ∧ ($mod.sf_text_at x0_packet (0 : Int) (3 : Int) b5_n (Makoto.toBool (x0_layout ≠ $mod.T_Layout.v_Fixed)))))))) →
  (h68 : match x0_raw with | some b0_s => (((((0 : Int) < b0_s.f_start) ∧ ((b0_s.f_start ≤ b0_s.f_end) ∧ (b0_s.f_end ≤ (3 : Int)))) ∧ ((3 : Int) ≤ (Makoto.Seq.len x0_packet))) ∧ ($mod.sf_prefix x0_packet (0 : Int) b0_s.f_start (Makoto.toBool (x0_layout = $mod.T_Layout.v_Dense)) (b0_s.f_end - b0_s.f_start))) | none => (¬($mod.sf_has_prefix x0_packet (0 : Int) (3 : Int) (Makoto.toBool (x0_layout = $mod.T_Layout.v_Dense)) (18446744073709551615 : Int) true))) →
  (x0_text = (none : Option $span)) ∧ (x0_raw = (some ({ f_start := (1 : Int), f_end := (3 : Int) } : $span)))"
claim 0 excessive_scalar "$write"
claim 0 invalid_tail "$read"
mutate() {
    changed=$(printf '%s\n' "$3" | sed "$2")
    [ "$changed" != "$3" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate valid_scalar '/(h1 /s/144 :/143 :/' "$write"
mutate in_range '/(h1 /s/244 :/243 :/' "$write"
mutate valid_tail '/(h1 /s/255 :/191 :/' "$read"
mutate bad_extent '/(h1 /s/(2 :/(3 :/' "$read"
mutate omitted_alias '/(h3 /d' "$write"
mutate wrong_endpoint '/f_end :=/s/(3 :/(2 :/' "$read"
mutate fixed '/(h2 /s/v_Dense/v_Fixed/' "$read"
mutate other_frame '/(h68 /s/x0_packet/x0_bad/g' "$read"
mutate wrong_input '/(h52 /s/x0_bad/x0_packet/g' "$write"
mutate other_selector '/(h68 /s/v_Dense/v_Compact/g' "$read"
mutate reference '/(h52 /s/x0_after = x0_before/x0_after = x0_bad/' "$write"
mutate wrong_type '/(h62 /s/sf_accepts/sf_other/' "$read"
mutate marker '/(h1 /s/(2 :/(130 :/' "$read"
mutate capture 's/b5_n/x0_layout/g' "$read"
mutate off_domain '/(h1 /s/255 :/256 :/' "$read"
bad_model() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$3"
    defs=$base
}
bad_model changed_upper 's/144 : Int/145 : Int/' "$write"
bad_model different_width 's/224 : Int/225 : Int/' "$read"
bad_model wrong_tail 's/191 : Int/255 : Int/' "$read"
bad_model short_prefix 's/(11 : Int)/(2 : Int)/' "$read"
bad_model changed_lead 's/194 : Int/195 : Int/' "$read"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Text rejection controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 8df16571f940a13ab45b10c5de1bf2f4caf4e33c4ff012201d6cb21e7d0b88c1 ]
    grep -q '^total 2804 .* textual 2 open 116$' "$tmp/out"
    echo 'Matched the ordered list of 116 open Norito statements.'
fi
