#!/bin/sh
# The checked 64-byte layout uses a dedicated profile. Profile 3
# keeps the 0.1 source renderer and prior inventories unchanged.
set -eu
export LC_ALL=C
derive=$1
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
pinned=$here/source-pinned
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
run_check() {
    expected=$1
    shift
    code=0
    "$derive" "$@" >"$tmp/result" || code=$?
    if [ "$code" != "$expected" ]; then
        echo "Unexpected status $code for $*" >&2
        cat "$tmp/result" >&2
        exit 1
    fi
    if [ "$code" = 1 ]; then test ! -s "$tmp/result"; fi
}
src=$pinned/sha2-current
pin=$src.pin
run_check 0 source-archive-v3 "$src" "$pin"
grep -q '^total 700 .* wide_layout 4 open 0$' "$tmp/result"
echo 'sha2-current established all 700 statements with 4 new proofs.'
run_check 1 source-archive-v2 "$src" "$pin"
sed 's@archive/3 archive-coverage-v153@archive/2 archive-coverage-v152@' "$pin" >"$tmp/old"
run_check 1 source-archive-v3 "$src" "$tmp/old"
sed 's@archive/3@archive/03@' "$pin" >"$tmp/bad"
run_check 1 source-archive-v3 "$src" "$tmp/bad"
sed 's/v153 /v152 /' "$pin" >"$tmp/bad"
run_check 1 source-archive-v3 "$src" "$tmp/bad"
cp -Rp "$src" "$tmp/changed"
echo '// changed bytes' >>"$tmp/changed/src/sha512.mkt"
run_check 1 source-archive-v3 "$tmp/changed" "$pin"
cp "$src/src/sha512.mkt" "$tmp/changed/src/"
echo '// changed contract bytes' >>"$tmp/changed/src/sha512.spec.mkt"
run_check 1 source-archive-v3 "$tmp/changed" "$pin"

# Exercise the new reasoning without depending on a particular package.
# Each change gets its own archive digest and the same invented ID.
digest() {
    if command -v sha256sum >/dev/null 2>&1; then
        hash=$(sha256sum < "$1")
    else
        hash=$(shasum -a 256 < "$1")
    fi
    echo "$hash" | cut -d' ' -f1
}
case_number=0
claim() {
    case_number=$((case_number+1))
    printf '%s\000sample::goal#s1.assert.1\000%s\000' "$defs" "$3" >"$tmp/example"
    run_check "$1" archive-coverage-v153 "$tmp/example" "$(digest "$tmp/example")"
    if [ "$1" = 0 ]; then
        grep -q '^total 1 .* wide_layout 1 open 0$' "$tmp/result"
    else
        grep -qx 'open sample::goal#s1.assert.1' "$tmp/result"
    fi || { echo "Unexpected result for $2" >&2; exit 1; }
}
replace() {
    printf '%s\n' "$1" | sed "$2"
}

mutate() {
    changed=$(replace "$1" "$3")
    test "$changed" != "$1"
    claim 3 "$2" "$changed"
}
change_model() {
    defs=$(replace "$base" "$3")
    test "$defs" != "$base"
    claim 3 "$2" "$1"
    defs=$base
}

base='namespace MakotoPkg

structure m_layout.T_Input where
  f_left : List Int
  f_right : List Int
deriving DecidableEq

def m_layout.sf_pair (x0_values : List Int) (x0_other : List Int) : List Int :=
  ([(Makoto.Seq.get x0_values (0 : Int)) % (18446744073709551616 : Int), (Makoto.Seq.get x0_values (1 : Int)) % (18446744073709551616 : Int), (Makoto.Seq.get x0_values (2 : Int)) % (18446744073709551616 : Int), (Makoto.Seq.get x0_values (7 : Int)) % (18446744073709551616 : Int), (Makoto.Seq.get x0_values (8 : Int)) % (18446744073709551616 : Int), (Makoto.Seq.get x0_values (5 : Int)) % (18446744073709551616 : Int), (Makoto.Seq.get x0_values (6 : Int)) % (18446744073709551616 : Int), (Makoto.Seq.get x0_values (7 : Int)) % (18446744073709551616 : Int)] : List Int)

def m_layout.sf_values (x0_arg : MakotoPkg.m_layout.T_Input) : List Int :=
  MakotoPkg.m_layout.sf_pair (Makoto.Seq.update x0_arg.f_left (0 : Int) (1 : Int)) (Makoto.Seq.update x0_arg.f_right (0 : Int) (2 : Int))

def m_layout.sf_element (x0_items : List Int) (x0_pos : Int) : Int :=
  ((Makoto.Seq.get x0_items (x0_pos / (8 : Int))) / (Makoto.pow2 (((7 : Int) - (x0_pos % (8 : Int))) * (8 : Int)))) % (256 : Int)

def m_layout.sf_render (x0_items : List Int) (x0_n : Int) : List Int :=
  @dite (List Int) ((((Makoto.Seq.len x0_items) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_items w0)) ∧ ((Makoto.Seq.get x0_items w0) ≤ (18446744073709551615 : Int)))))) ∧ (((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (64 : Int)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then (List.replicate (64 : Nat) (0 : Int)) else (Makoto.Seq.update (MakotoPkg.m_layout.sf_render x0_items (x0_n - (1 : Int))) (x0_n - (1 : Int)) (MakotoPkg.m_layout.sf_element x0_items (x0_n - (1 : Int))))) (fun g0 => ([] : List Int))
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
defs=$base
render="∀ (x0_arg : MakotoPkg.m_layout.T_Input),
  ((Makoto.Seq.len (MakotoPkg.m_layout.sf_render (MakotoPkg.m_layout.sf_values x0_arg) (64 : Int))) = (64 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (64 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get (MakotoPkg.m_layout.sf_render (MakotoPkg.m_layout.sf_values x0_arg) (64 : Int)) w0)) ∧ ((Makoto.Seq.get (MakotoPkg.m_layout.sf_render (MakotoPkg.m_layout.sf_values x0_arg) (64 : Int)) w0) ≤ (255 : Int)))))"
claim 0 range "$render"
mutate "$render" range-missing 's/w0 < (64 :/w0 < (65 :/'
mutate "$render" range-bound 's/255 :/254 :/'
mutate "$render" range-count 's/= (64 :/= (63 :/'
change_model "$render" range-length 's/replicate (64 :/replicate (63 :/'
change_model "$render" range-domain 's/x0_n ≤ (64 :/x0_n ≤ (63 :/'
change_model "$render" range-base 's/(64 : Nat) (0 : Int)/(64 : Nat) (300 : Int)/'
change_model "$render" range-word 's/18446744073709551616/18446744073709551617/'
change_model "$render" range-residue 's/% (256 :/% (257 :/'
change_model "$render" range-recursion 's/x0_n - (1 :/x0_n - (2 :/'

step="∀ (cw17_0 : List Int) (x3_items : List Int) (x1_buffer : List Int) (x1_i : Int) (t8_0 : Bool) (t9_0 : Int) (t10_0 : Int) (t11_0 : Int) (x0_shift : Int) (t12_0 : Int) (t13_0 : Int) (t14_0 : Int) (t15_0 : Int) (t16_0 : Int) (t17_0 : Int) (x2_buffer : List Int) (t18_0 : Int) (t19_0 : Int) (x2_i : Int),
  (h45 : ((Makoto.Seq.len cw17_0) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get cw17_0 w0)) ∧ ((Makoto.Seq.get cw17_0 w0) ≤ (18446744073709551615 : Int)))))) →
  (h48 : x3_items = cw17_0) →
  (h54 : ((0 : Int) ≤ x1_i) ∧ (x1_i ≤ (18446744073709551615 : Int))) →
  (h56 : x1_buffer = (MakotoPkg.m_layout.sf_render x3_items x1_i)) →
  (h57 : t8_0 = (decide (x1_i < (64 : Int)))) →
  (h58 : t8_0 = true) →
  (h59 : t9_0 = (x1_i % (8 : Int))) →
  (h61 : t10_0 = t9_0) →
  (h63 : t11_0 = ((7 : Int) - t10_0)) →
  (h65 : x0_shift = (t11_0 * (8 : Int))) →
  (h67 : t12_0 = x1_i) →
  (h70 : t13_0 = (x1_i / (8 : Int))) →
  (h72 : t14_0 = t13_0) →
  (h75 : t15_0 = (Makoto.Seq.get x3_items t14_0)) →
  (h77 : t16_0 = (t15_0 / (Makoto.pow2 x0_shift))) →
  (h79 : t17_0 = (t16_0 % (256 : Int))) →
  (h81 : x2_buffer = (Makoto.Seq.update x1_buffer t12_0 t17_0)) →
  (h83 : t18_0 = x1_i) →
  (h85 : t19_0 = (t18_0 + (1 : Int))) →
  (h87 : x2_i = t19_0) →
  x2_buffer = (MakotoPkg.m_layout.sf_render x3_items x2_i)"
claim 0 step "$step"
mutate "$step" step-domain '/(h45 :/d'
mutate "$step" step-lower '/(h54 :/d'
mutate "$step" step-limit '/(h57 :/s/64 :/65 :/'
mutate "$step" step-test '/(h58 :/s/true/false/'
mutate "$step" step-order '/(h63 :/s/7 :/6 :/'
mutate "$step" step-position '/(h67 :/s/x1_i/t9_0/'
mutate "$step" step-update '/(h81 :/s/t12_0/t9_0/'
mutate "$step" step-increment '/(h85 :/s/1 :/2 :/'
change_model "$step" step-width 's/x0_pos % (8 :/x0_pos % (7 :/'
change_model "$step" step-declaration 's/Classical.propDecidable/other/'

base='namespace MakotoPkg

inductive m_presets.T_Mode where
  | v_One | v_Two
deriving DecidableEq

structure m_presets.T_Config where
  f_algorithm : MakotoPkg.m_presets.T_Mode
  f_state : List Int
  f_block : List Int
  f_low : Int
  f_high : Int
deriving DecidableEq

def m_presets.sf_chosen : MakotoPkg.m_presets.T_Config :=
  ({ f_algorithm := MakotoPkg.m_presets.T_Mode.v_One, f_state := ([(0 : Int), (18446744073709551615 : Int)] : List Int), f_block := List.replicate (3 : Nat) (0 : Int), f_low := (0 : Int), f_high := (0 : Int) } : MakotoPkg.m_presets.T_Config)

end MakotoPkg
'
defs=$base
call="∀ (x0_tag : MakotoPkg.m_presets.T_Mode) (x0_a : List Int) (x0_b : List Int) (x0_chosen : List Int) (x0_state : List Int) (x0_empty : List Int) (x0_out : MakotoPkg.m_presets.T_Config),
  (h1 : (x0_tag = MakotoPkg.m_presets.T_Mode.v_One) → (x0_a = ([(0 : Int), (18446744073709551615 : Int)] : List Int))) →
  (h2 : (x0_tag = MakotoPkg.m_presets.T_Mode.v_Two) → (x0_b = ([(15 : Int), (7 : Int)] : List Int))) →
  (h3 : (x0_tag = MakotoPkg.m_presets.T_Mode.v_One) → (x0_chosen = x0_a)) →
  (h4 : (x0_tag = MakotoPkg.m_presets.T_Mode.v_Two) → (x0_chosen = x0_b)) →
  (h5 : x0_state = x0_chosen) →
  (h6 : x0_empty = (List.replicate (3 : Nat) (0 : Int))) →
  (h7 : x0_out = ({ f_algorithm := x0_tag, f_state := x0_state, f_block := x0_empty, f_low := (0 : Int), f_high := (0 : Int) } : MakotoPkg.m_presets.T_Config)) →
  (x0_tag = MakotoPkg.m_presets.T_Mode.v_One) → (x0_out = MakotoPkg.m_presets.sf_chosen)"
claim 0 preset "$call"
mutate "$call" preset-guard "\$s/v_One/v_Two/"
mutate "$call" preset-literal '/(h1 :/s/18446744073709551615/42/'
mutate "$call" preset-join '/(h3 :/s/x0_a/x0_b/'
mutate "$call" preset-block '/(h6 :/s/3 :/4 :/'
mutate "$call" preset-low '/(h7 :/s/f_low := (0/f_low := (1/'
change_model "$call" preset-label 's/\.v_One/.v_Two/'
change_model "$call" preset-high 's/f_high := (0/f_high := (1/'
change_model "$call" preset-mode 's/| v_One/| v_Missing/'

base='namespace MakotoPkg

inductive m_two.T_Mode where
  | v_First | v_Second | v_Second_224 | v_Second_256
deriving DecidableEq

structure m_two.T_Record where
  f_algorithm : MakotoPkg.m_two.T_Mode
  f_state : List Int
  f_block : List Int
  f_low : Int
  f_high : Int
deriving DecidableEq

def m_two.sf_combine (x0_initial : List Int) (x0_block : List Int) : List Int :=
  ([] : List Int)

def m_two.sf_pad (x0_block : List Int) (x0_start : Int) (x0_end : Int) : List Int :=
  ([] : List Int)

def m_two.sf_mark (x0_block : List Int) (x0_high : Int) (x0_low : Int) (x0_n : Int) : List Int :=
  ([] : List Int)

def m_two.sf_finish (x0_source : MakotoPkg.m_two.T_Record) : List Int :=
  MakotoPkg.m_two.sf_combine (if (x0_source.f_low % (128 : Int)) ≥ (112 : Int) then (MakotoPkg.m_two.sf_combine x0_source.f_state (MakotoPkg.m_two.sf_pad (Makoto.Seq.update x0_source.f_block (x0_source.f_low % (128 : Int)) (128 : Int)) ((x0_source.f_low % (128 : Int)) + (1 : Int)) (128 : Int))) else x0_source.f_state) (MakotoPkg.m_two.sf_mark (if (x0_source.f_low % (128 : Int)) ≥ (112 : Int) then (List.replicate (128 : Nat) (0 : Int)) else (MakotoPkg.m_two.sf_pad (Makoto.Seq.update x0_source.f_block (x0_source.f_low % (128 : Int)) (128 : Int)) ((x0_source.f_low % (128 : Int)) + (1 : Int)) (128 : Int))) (Makoto.bor (64 : Nat) false ((x0_source.f_high * (8 : Int)) % (18446744073709551616 : Int)) (x0_source.f_low / (2305843009213693952 : Int))) ((x0_source.f_low * (8 : Int)) % (18446744073709551616 : Int)) (8 : Int))

def m_two.sf_collect (x0_items : List Int) (x0_n : Int) : List Int :=
  (List.replicate x0_n.toNat (0 : Int))

def m_two.sf_full (x0_source : MakotoPkg.m_two.T_Record) : List Int :=
  MakotoPkg.m_two.sf_collect (MakotoPkg.m_two.sf_finish x0_source) (64 : Int)

end MakotoPkg
'
defs=$base
two="∀ (x0_source : MakotoPkg.m_two.T_Record) (x0_out : List Int) (t0_0 : MakotoPkg.m_two.T_Mode) (t1_0 : Int) (t1_1 : Int) (t1_2 : Int) (t1_3 : Int) (t1_4 : Int) (x0_width : Int) (t2_0 : Int) (t3_0 : Bool) (x0_state : List Int) (x0_block : List Int) (t4_0 : Int) (t5_0 : Int) (x0_used : Int) (t6_0 : Int) (x1_block : List Int) (t7_0 : Int) (cw19_0 : List Int) (x2_block : List Int) (t8_0 : Bool) (cw22_0 : List Int) (x1_state : List Int) (t9_0 : List Int) (x3_block : List Int) (x2_state : List Int) (x4_block : List Int) (t10_0 : Int) (t11_0 : Int) (t12_0 : Int) (t13_0 : Int) (x0_high_bits : Int) (t14_0 : Int) (t15_0 : Int) (cw32_0 : List Int) (x5_block : List Int) (cw33_0 : List Int) (x3_state : List Int) (x1_out : List Int) (x1_i : Int) (t16_0 : Bool),
  (h23 : x0_state = x0_source.f_state) →
  (h25 : x0_block = x0_source.f_block) →
  (h27 : t4_0 = x0_source.f_low) →
  (h29 : t5_0 = (t4_0 % (128 : Int))) →
  (h31 : x0_used = t5_0) →
  (h33 : t6_0 = x0_used) →
  (h36 : x1_block = (Makoto.Seq.update x0_block t6_0 (128 : Int))) →
  (h38 : t7_0 = (x0_used + (1 : Int))) →
  (h42 : cw19_0 = (MakotoPkg.m_two.sf_pad x1_block t7_0 (128 : Int))) →
  (h43 : x2_block = cw19_0) →
  (h44 : t8_0 = (decide (x0_used ≥ (112 : Int)))) →
  (h48 : (t8_0 = true) → (cw22_0 = (MakotoPkg.m_two.sf_combine x0_state x2_block))) →
  (h49 : (t8_0 = true) → (x1_state = cw22_0)) →
  (h50 : (t8_0 = true) → (t9_0 = (List.replicate (128 : Nat) (0 : Int)))) →
  (h52 : (t8_0 = true) → (x3_block = t9_0)) →
  (h54 : (t8_0 = true) → (x2_state = x1_state)) →
  (h55 : (t8_0 = false) → (x2_state = x0_state)) →
  (h56 : (t8_0 = true) → (x4_block = x3_block)) →
  (h57 : (t8_0 = false) → (x4_block = x2_block)) →
  (h58 : t10_0 = x0_source.f_high) →
  (h60 : t11_0 = ((t10_0 * (8 : Int)) % (18446744073709551616 : Int))) →
  (h62 : t12_0 = x0_source.f_low) →
  (h64 : t13_0 = (t12_0 / (2305843009213693952 : Int))) →
  (h66 : x0_high_bits = (Makoto.bor (64 : Nat) false t11_0 t13_0)) →
  (h68 : t14_0 = x0_source.f_low) →
  (h70 : t15_0 = ((t14_0 * (8 : Int)) % (18446744073709551616 : Int))) →
  (h74 : cw32_0 = (MakotoPkg.m_two.sf_mark x4_block x0_high_bits t15_0 (8 : Int))) →
  (h75 : x5_block = cw32_0) →
  (h78 : cw33_0 = (MakotoPkg.m_two.sf_combine x2_state x5_block)) →
  (h79 : x3_state = cw33_0) →
  (h85 : x1_i ≤ (64 : Int)) →
  (h86 : x1_out = (MakotoPkg.m_two.sf_collect x3_state x1_i)) →
  (h87 : t16_0 = (decide (x1_i < (64 : Int)))) →
  (h88 : t16_0 = false) →
  x1_out = (MakotoPkg.m_two.sf_full x0_source)"
claim 0 exit "$two"
mutate "$two" exit-upper '/(h85 :/d'
mutate "$two" exit-guard '/(h88 :/s/false/true/'
mutate "$two" exit-first '/(h54 :/d'
mutate "$two" exit-second '/(h57 :/d'
mutate "$two" exit-selection '/(h79 :/s/cw33_0/x0_state/'
mutate "$two" exit-count '/(h74 :/s/(8 :/(7 :/'
change_model "$two" exit-wrapper 's/finish x0_source) (64 :/finish x0_source) (63 :/'
change_model "$two" exit-field 's/ f_high : Int/ f_high : Bool/'
change_model "$two" exit-argument 's/x0_source.f_high/x0_source.f_low/'
echo "Wide layout profile passed $case_number proof controls."
