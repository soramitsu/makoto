#!/bin/sh
# Check invalid tags, truncated reads, insufficient writes and preservation.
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
    "$derive" archive-coverage-v99 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* refused 1 open 0$' "$tmp/out"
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
  f_tag : Int
  f_start : Int
  f_end : Int
deriving DecidableEq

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
vars="∀ (x0_bytes : List Int) (x0_prior : List Int) (x0_post : List Int) (x0_data : List Int) (x0_layout : $ty) (x0_selector : $ty) (x0_write : Option Int) (x0_read : Option $span) (x0_bad : List Int) (x0_small : List Int) (x0_short : Option $span) (x0_failure : Option Int),
  (h1 : x0_bytes = ([(8 : Int), (0 : Int)] : List Int)) →
  (h2 : (Makoto.Seq.len x0_post) = (12 : Int)) →
  (h3 : x0_layout = $ty.v_Compact) →
  (h4 : x0_selector = $ty.v_Fixed) →
  (h5 : x0_data = x0_post) →
  (h6 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_post)) → (((0 : Int) ≤ (Makoto.Seq.get x0_post w0)) ∧ ((Makoto.Seq.get x0_post w0) ≤ (255 : Int))))) →"
compound="$vars
  (h7 : x0_bad = ([(255 : Int), (0 : Int)] : List Int)) →
  (h8 : (Makoto.Seq.len x0_small) = (Makoto.Seq.len x0_data)) →
  (h9 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_small)) → (((0 : Int) ≤ (Makoto.Seq.get x0_small w0)) ∧ ((Makoto.Seq.get x0_small w0) ≤ (255 : Int))))) →
  (h44 : match x0_write with | some b0_n => (((($mod.sf_wrote x0_prior x0_post (0 : Int) b0_n) ∧ ((0 : Int) < b0_n)) ∧ ((Makoto.Seq.get x0_post (0 : Int)) = (if true = true then (1 : Int) else (0 : Int)))) ∧ ($mod.sf_bytes_after_prefix x0_post ((0 : Int) + (1 : Int)) b0_n (Makoto.toBool (x0_layout ≠ $mod.T_Layout.v_Fixed)) x0_bytes)) | none => ((x0_post = x0_prior) ∧ ((((0 : Int) + (1 : Int)) + ($mod.sf_field_size (Makoto.toBool (x0_layout ≠ $mod.T_Layout.v_Fixed)) (Makoto.Seq.len x0_bytes))) > (Makoto.Seq.len x0_post)))) →
  (h61 : match x0_read with | some b0_s => (((((((0 : Int) < b0_s.f_start) ∧ ((b0_s.f_start ≤ b0_s.f_end) ∧ (b0_s.f_end ≤ (2 : Int)))) ∧ ((2 : Int) ≤ (Makoto.Seq.len x0_bad))) ∧ (b0_s.f_tag ≤ (1 : Int))) ∧ (b0_s.f_tag = (Makoto.Seq.get x0_bad (0 : Int)))) ∧ (((b0_s.f_tag = (0 : Int)) → ((b0_s.f_start = ((0 : Int) + (1 : Int))) ∧ (b0_s.f_end = b0_s.f_start))) ∧ ((¬(b0_s.f_tag = (0 : Int))) → ($mod.sf_prefix x0_bad ((0 : Int) + (1 : Int)) b0_s.f_start (Makoto.toBool (x0_layout ≠ $mod.T_Layout.v_Fixed)) (b0_s.f_end - b0_s.f_start))))) | none => (((((2 : Int) > (Makoto.Seq.len x0_bad)) ∨ ((0 : Int) ≥ (2 : Int))) ∨ ((Makoto.Seq.get x0_bad (0 : Int)) > (1 : Int))) ∨ (((Makoto.Seq.get x0_bad (0 : Int)) ≠ (0 : Int)) ∧ (¬($mod.sf_has_prefix x0_bad ((0 : Int) + (1 : Int)) (2 : Int) (Makoto.toBool (x0_layout ≠ $mod.T_Layout.v_Fixed)) (18446744073709551615 : Int) true))))) →
  (h67 : match x0_short with | some b0_s => (((((((0 : Int) < b0_s.f_start) ∧ ((b0_s.f_start ≤ b0_s.f_end) ∧ (b0_s.f_end ≤ (3 : Int)))) ∧ ((3 : Int) ≤ (Makoto.Seq.len x0_data))) ∧ (b0_s.f_tag ≤ (1 : Int))) ∧ (b0_s.f_tag = (Makoto.Seq.get x0_data (0 : Int)))) ∧ ($mod.sf_prefix x0_data ((0 : Int) + (1 : Int)) b0_s.f_start (Makoto.toBool (x0_layout ≠ $mod.T_Layout.v_Fixed)) (b0_s.f_end - b0_s.f_start))) | none => (((((3 : Int) > (Makoto.Seq.len x0_data)) ∨ ((0 : Int) ≥ (3 : Int))) ∨ ((Makoto.Seq.get x0_data (0 : Int)) > (1 : Int))) ∨ (¬($mod.sf_has_prefix x0_data ((0 : Int) + (1 : Int)) (3 : Int) (Makoto.toBool (x0_layout ≠ $mod.T_Layout.v_Fixed)) (18446744073709551615 : Int) true)))) →
  (h77 : match x0_failure with | some b0_n => (((($mod.sf_wrote x0_data x0_small (6 : Int) b0_n) ∧ ((6 : Int) < b0_n)) ∧ ((Makoto.Seq.get x0_small (6 : Int)) = (if false = true then (1 : Int) else (0 : Int)))) ∧ ($mod.sf_bytes_after_prefix x0_small ((6 : Int) + (1 : Int)) b0_n (Makoto.toBool (x0_selector ≠ $mod.T_Layout.v_Fixed)) x0_bytes)) | none => ((x0_small = x0_data) ∧ ((((6 : Int) + (1 : Int)) + ($mod.sf_field_size (Makoto.toBool (x0_selector ≠ $mod.T_Layout.v_Fixed)) (Makoto.Seq.len x0_bytes))) > (Makoto.Seq.len x0_small)))) →
  (((x0_read = (none : Option $span)) ∧ (x0_short = (none : Option $span))) ∧ (x0_failure = (none : Option Int))) ∧ (x0_small = x0_data)"
claim 0 all_arms "$compound"
tight=$(printf '%s\n' "$compound" | sed '/(h77 /s/(6 :/(2 :/g;/(h7 /s/(255 :/(2 :/')
claim 0 one_short "$tight"
zero_tag=$(printf '%s\n' "$compound" | sed '/(h44 /s/true = true/false = true/g')
claim 0 required_false "$zero_tag"
mutate() {
    changed=$(printf '%s\n' "$3" | sed "$2")
    [ "$changed" != "$3" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate valid_tag '/(h7 /s/(255 :/(0 :/' "$compound"
mutate missing_tag '/(h7 /d' "$compound"
mutate valid_range '/(h67 /s/(3 :/(4 :/g' "$compound"
mutate other_payload '/(h67 /s/x0_data/x0_prior/g' "$compound"
mutate no_initial_write '/(h44 /d' "$compound"
mutate no_failing_write '/(h77 /d' "$compound"
mutate no_capacity '/(h8 /d' "$compound"
mutate no_domain '/(h9 /d' "$compound"
mutate other_input '/(h77 /s/x0_data/x0_prior/g' "$compound"
mutate altered_tag '/(h44 /s/true = true/true = false/g' "$compound"
mutate stale_copy 's/x0_small = x0_data/x0_small = x0_prior/' "$compound"
mutate other_read 's/x0_short = (none/x0_read = (none/' "$compound"
mutate earlier_write 's/x0_failure = (none/x0_write = (none/' "$compound"
mutate fits '/(h77 /s/(2 :/(1 :/g' "$tight"
mutate shorter_mode '/(h4 /s/v_Fixed/v_Compact/' "$tight"
mutate no_payload '/(h1 /s/\[.*\]/[]/' "$tight"
mutate captured 's/b0_n/x0_bytes/g' "$compound"
mutate bad_prefix '/(h67 /s/sf_prefix/sf_other/' "$tight"
mutate single_arm 's/) ∧ (x0_small =/) ∨ (x0_small =/' "$tight"
bad_model() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$3"
    defs=$base
}
bad_model extra_field '/  f_tag : Int/p' "$tight"
bad_model missing_prefix 's/sf_prefix x0_data/sf_other x0_data/' "$tight"
bad_model wrong_size 's/x0_size + (if/x0_size - (if/' "$compound"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Rejected fields controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = b7cd491e3ae2bf243507dfad460ae865197e875dc8f5f6fecf8501d4d76cd332 ]
    grep -q '^total 2804 .* refused 1 open 107$' "$tmp/out"
    echo 'Matched the ordered list of 107 open Norito statements.'
fi
