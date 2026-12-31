#!/bin/sh
# Check both arms of an optional writer result, including every failure alternative.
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
    "$derive" archive-coverage-v69 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* wrapped 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

def m_test.sf_allowed (x0_w : Int) : Prop :=
  (((x0_w = (1 : Int)) ∨ (x0_w = (2 : Int))) ∨ (x0_w = (4 : Int))) ∨ (x0_w = (8 : Int))

def m_test.sf_capacity (x0_radix : Int) (x0_n : Int) : Int :=
  if g0 : (x0_radix > (0 : Int)) ∧ (x0_n ≥ (0 : Int)) then (if c1 : x0_n = (0 : Int) then (1 : Int) else (x0_radix * (MakotoPkg.m_test.sf_capacity x0_radix (x0_n - (1 : Int))))) else (0 : Int)
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_test.sf_valid (x0_data : List Int) (x0_a : Int) (x0_n : Int) : Prop :=
  x0_n > x0_a

end MakotoPkg
'
defs=$base
width='MakotoPkg.m_test.sf_allowed'
power='MakotoPkg.m_test.sf_capacity'
valid='MakotoPkg.m_test.sf_valid'
vars='∀ (x0_o : List Int) (x0_s : List Int) (x0_at : Int) (x0_n : Int) (x0_w : Int) (x0_value : Int) (x0_ok : Bool) (cr7 : Option Int) (cw7_0 : List Int) (x1_o : List Int) (t1_0 : Option Int),'
old='match cr7 with | some b0_i =>'
new='match t1_0 with | some b0_i =>'
alias='(h6 : x1_o = cw7_0) →
  (h7 : t1_0 = cr7) →'
nonzero="$vars
  (h1 : x0_w ≠ (1 : Int)) →
  (h2 : x0_value > (0 : Int)) →
  (h3 : $old ((b0_i = (x0_at + x0_w)) ∧ ($width x0_w)) | none => ((cw7_0 = x0_o) ∧ ((¬($width x0_w)) ∨ (x0_at > (Makoto.Seq.len cw7_0))))) →
  $alias
  $new (((x0_w > (1 : Int)) ∧ (b0_i = (x0_at + x0_w))) ∧ (x0_value > (0 : Int))) | none => ((x1_o = x0_o) ∧ ((x0_at > (Makoto.Seq.len x1_o)) ∨ ((x0_value = (0 : Int)) ∨ (¬($width x0_w)))))"
claim 0 nonzero "$nonzero"
claim 3 width_one "$(printf '%s' "$nonzero" | sed '/(h1 :/d')"
claim 3 width_unguarded "$(printf '%s' "$nonzero" | sed '/(h3 :/s/∧/∨/')"
claim 3 different_payload "$(printf '%s' "$nonzero" | sed '/^  match /s/b0_i = (/b0_i > (/')"
claim 3 wrong_old_value "$(printf '%s' "$nonzero" | sed '/(h3 :/s/cw7_0 = x0_o/cw7_0 = x0_s/')"
claim 3 no_output_alias "$(printf '%s' "$nonzero" | sed '/(h6 :/d')"
claim 3 guarded_alias "$(printf '%s' "$nonzero" | sed '/(h7 :/s/t1_0 = cr7/(x0_ok = false) → (t1_0 = cr7)/')"
claim 3 missing_failure "$(printf '%s' "$nonzero" | sed '/^  match /s/x0_at > /x0_at < /')"
claim 3 conjunction_required "$(printf '%s' "$nonzero" | sed '/^  match /s/∨/∧/')"
claim 3 capture "$(printf '%s' "$nonzero" | sed 's/b0_i/x0_w/g')"
claim 3 no_value "$(printf '%s' "$nonzero" | sed '/(h2 :/d')"
four="$vars
  (h1 : x0_value ≤ (4294967295 : Int)) →
  (h2 : x0_at ≥ (0 : Int)) →
  (h3 : $old (b0_i = (x0_at + (4 : Int))) | none => ((cw7_0 = x0_o) ∧ (((¬($width (4 : Int))) ∨ ((x0_at + (4 : Int)) > (Makoto.Seq.len cw7_0))) ∨ (x0_value ≥ ($power (256 : Int) (4 : Int)))))) →
  $alias
  $new ((b0_i = (x0_at + (4 : Int))) ∧ (x0_at ≥ (0 : Int))) | none => ((x1_o = x0_o) ∧ ((x0_at + (4 : Int)) > (Makoto.Seq.len x1_o)))"
claim 0 four "$four"
claim 3 too_large "$(printf '%s' "$four" | sed 's/4294967295/4294967296/')"
claim 3 wrong_radix "$(printf '%s' "$four" | sed 's/256 : Int/255 : Int/')"
claim 3 wrong_count "$(printf '%s' "$four" | sed 's/256 : Int) (4/256 : Int) (3/')"
claim 3 negated_capacity "$(printf '%s' "$four" | sed 's/x0_value ≥/x0_value </')"
defs=$(printf '%s' "$base" | sed 's/x0_w = (4 : Int)/x0_w = (0 : Int)/')
defs="$defs
"
claim 3 wrong_set "$four"
claim 3 admits_zero "$nonzero"
defs=$(printf '%s' "$base" | sed 's/x0_radix \*/x0_radix +/')
defs="$defs
"
claim 3 changed_capacity "$four"
defs=$base
observe="$vars
  (h1 : x0_n = (Makoto.Seq.len x0_s)) →
  (h2 : (x0_ok = true) ↔ ($valid x0_s (0 : Int) x0_n)) →
  (h3 : x0_ok = true) →
  (h4 : $old (b0_i = x0_at) | none => ((cw7_0 = x0_o) ∧ (x0_at > (Makoto.Seq.len cw7_0)))) →
  $alias
  $new ((b0_i = x0_at) ∧ ($valid x0_s (0 : Int) (Makoto.Seq.len x0_s))) | none => ((x1_o = x0_o) ∧ ((x0_at > (Makoto.Seq.len x1_o)) ∨ (x0_ok = false)))"
claim 0 observe "$observe"
claim 3 wrong_boolean "$(printf '%s' "$observe" | sed '/(h3 :/s/true/false/')"
claim 3 wrong_span "$(printf '%s' "$observe" | sed '/(h2 :/s/x0_s/x0_o/')"
claim 3 wrong_end "$(printf '%s' "$observe" | sed '/(h1 :/d')"
claim 3 wrong_direction "$(printf '%s' "$observe" | sed '/(h2 :/s/↔/←/')"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Wrapper contracts controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 19770c260e6b86474e8390329907555e564ff8560c1a463193fd4330c9a62978 ]
    grep -q '^total 2804 .* wrapped 3 open 204$' "$tmp/out"
    echo 'Matched the ordered list of 204 open Norito statements.'
fi
