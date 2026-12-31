#!/bin/sh
# Check the bound, both index expressions, their exact wiring into the single byte update and the unit increment.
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
    "$derive" archive-coverage-v150 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* digitstep 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

def m_layout.sf_element (x0_items : List Int) (x0_pos : Int) : Int :=
  ((Makoto.Seq.get x0_items (x0_pos / (4 : Int))) / (Makoto.pow2 (((3 : Int) - (x0_pos % (4 : Int))) * (8 : Int)))) % (256 : Int)

def m_layout.sf_render (x0_items : List Int) (x0_n : Int) : List Int :=
  @dite (List Int) ((((Makoto.Seq.len x0_items) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_items w0)) ∧ ((Makoto.Seq.get x0_items w0) ≤ (4294967295 : Int)))))) ∧ (((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (32 : Int)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then (List.replicate (32 : Nat) (0 : Int)) else (Makoto.Seq.update (MakotoPkg.m_layout.sf_render x0_items (x0_n - (1 : Int))) (x0_n - (1 : Int)) (MakotoPkg.m_layout.sf_element x0_items (x0_n - (1 : Int))))) (fun g0 => ([] : List Int))
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
defs=$base
step="∀ (cw17_0 : List Int) (x3_items : List Int) (x1_buffer : List Int) (x1_i : Int) (t8_0 : Bool) (t9_0 : Int) (t10_0 : Int) (t11_0 : Int) (x0_shift : Int) (t12_0 : Int) (t13_0 : Int) (t14_0 : Int) (t15_0 : Int) (t16_0 : Int) (t17_0 : Int) (x2_buffer : List Int) (t18_0 : Int) (t19_0 : Int) (x2_i : Int),
  (h45 : ((Makoto.Seq.len cw17_0) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get cw17_0 w0)) ∧ ((Makoto.Seq.get cw17_0 w0) ≤ (4294967295 : Int)))))) →
  (h48 : x3_items = cw17_0) →
  (h54 : ((0 : Int) ≤ x1_i) ∧ (x1_i ≤ (18446744073709551615 : Int))) →
  (h56 : x1_buffer = (MakotoPkg.m_layout.sf_render x3_items x1_i)) →
  (h57 : t8_0 = (decide (x1_i < (32 : Int)))) →
  (h58 : t8_0 = true) →
  (h59 : t9_0 = (x1_i % (4 : Int))) →
  (h61 : t10_0 = t9_0) →
  (h63 : t11_0 = ((3 : Int) - t10_0)) →
  (h65 : x0_shift = (t11_0 * (8 : Int))) →
  (h67 : t12_0 = x1_i) →
  (h70 : t13_0 = (x1_i / (4 : Int))) →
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
mutate() {
    changed=$(printf '%s\n' "$step" | sed "$2")
    [ "$changed" != "$step" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate shape '/(h45 /s/(8 : Int)/(7 : Int)/'
mutate input '/(h48 /d'
mutate domain '/(h54 /d'
mutate previous '/(h56 /s/sf_render/sf_other/'
mutate count '/(h57 /s/</≤/'
mutate exit '/(h58 /s/true/false/'
mutate position '/(h59 /s/(4 : Int)/(3 : Int)/'
mutate remainder '/(h61 /d'
mutate order '/(h63 /s/(3 : Int)/(0 : Int)/'
mutate bits '/(h65 /s/(8 : Int)/(7 : Int)/'
mutate offset '/(h67 /s/x1_i/x2_i/'
mutate quotient '/(h70 /s/(4 : Int)/(5 : Int)/'
mutate alias '/(h72 /d'
mutate source '/(h75 /s/x3_items/x1_buffer/'
mutate shift '/(h77 /s/x0_shift/x1_i/'
mutate byte '/(h79 /s/256/128/'
mutate store '/(h81 /s/t12_0/t14_0/'
mutate cursor '/(h83 /d'
mutate delta '/(h85 /s/(1 : Int)/(2 : Int)/'
mutate final '/(h87 /d'
mutate type 's/t15_0 : Int/t15_0 : Bool/'
mutate wrong "\$s/x2_buffer/x1_buffer/"
bad_schema() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$step"
    defs=$base
}
bad_schema divisor 's#x0_pos / (4#x0_pos / (3#'
bad_schema remainder 's/x0_pos % (4/x0_pos % (3/'
bad_schema arithmetic 's/(3 : Int) -/(3 : Int) +/'
bad_schema shift 's/(8 : Int)))) %/(7 : Int)))) %/'
bad_schema changed 's/256/255/'
bad_schema callback 's/sf_element x0_items/sf_digit x0_items/'
bad_schema initial 's/(32 : Nat)/(31 : Nat)/'
bad_schema recurrence 's/(x0_n - (1/(x0_n - (2/g'
bad_schema guard 's/≤ (32 : Int)/≤ (31 : Int)/'
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Byte store controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = ee7bbe1170103c99b5b8bd04b2676e9a009c977e7b133e6ef8d56be038434901 ]
    grep -q '^total 2804 .* digitstep 1 open 9$' "$tmp/out"
    echo 'Matched the ordered list of 9 open Norito statements.'
fi
