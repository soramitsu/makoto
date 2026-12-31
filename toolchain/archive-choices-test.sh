#!/bin/sh
# Check both sides of a conditional under an option return.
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
    "$derive" archive-coverage-v59 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* choices 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

inductive m_sample.T_Mode where
  | v_Short | v_Long | v_Packed
deriving DecidableEq
instance : Inhabited MakotoPkg.m_sample.T_Mode := ⟨MakotoPkg.m_sample.T_Mode.v_Short⟩

end MakotoPkg
'
defs=$base
ty='MakotoPkg.m_sample.T_Mode'
variant="$ty.v_Long"
choice="(if x0_kind = $variant then (7 : Int) else (3 : Int))"
head="∀ (x0_kind : $ty) (x0_item : $ty) (x0_flag : Bool) (x0_size : Int) (x0_at : Int) (x0_out : Option Int),
  (h1 : x0_item = $variant) →"
yes="$head
  (h2 : x0_flag = (decide (x0_kind = x0_item))) →
  (h3 : (x0_flag = true) → (x0_size = (7 : Int))) →
  (h4 : (x0_flag = false) → (x0_size = (3 : Int))) →
  (h5 : x0_out = (some x0_size)) →
  match x0_out with | some b3_n => (b3_n = $choice) | none => False"
claim 0 some "$yes"
claim 3 wrong_variant "$(printf '%s' "$yes" | sed '/(h1 :/s/v_Long/v_Packed/')"
claim 3 absent_outcome "$(printf '%s' "$yes" | sed '/(h4 :/d')"
claim 3 changed_outcome "$(printf '%s' "$yes" | sed '/(h3 :/s/7 : Int/9 : Int/')"
claim 3 reversed "$(printf '%s' "$yes" | sed '/(h2 :/s/x0_kind =/x0_kind ≠/')"
claim 3 missing_subject "$(printf '%s' "$yes" | sed '/(h5 :/d')"
no="$head
  (h2 : x0_flag = (decide (x0_kind ≠ x0_item))) →
  (h3 : x0_size = (if x0_flag = true then (3 : Int) else (7 : Int))) →
  (h4 : x0_at < x0_size) →
  (h5 : x0_out = (none : Option Int)) →
  match x0_out with | some b3_n => False | none => (x0_at < $choice)"
claim 0 none "$no"
claim 3 wrong_comparison "$(printf '%s' "$no" | sed '/(h2 :/s/x0_kind ≠/x0_kind =/')"
claim 3 wrong_arm "$(printf '%s' "$no" | sed '/(h5 :/s/(none : Option Int)/(some x0_size)/')"
claim 3 missing_relation "$(printf '%s' "$no" | sed '/(h4 :/d')"
claim 3 inactive_alias "$(printf '%s' "$no" | sed '/(h1 :/s/h1 : /h1 : (x0_at = (1 : Int)) → /')"
claim 3 wrong_boundary "$(printf '%s' "$no" | sed '/(h4 :/s/x0_at </x0_at ≤/')"
defs=$(printf '%s' "$base" | sed 's/v_Long/v_Other/g')
defs="$defs
"
claim 3 undeclared "$yes"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Conditional return controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 1495a27572c7745c1f62502c1e138730ba2fb3ad21d9e16570c3affc041078d2 ]
    grep -q '^total 2804 .* open 243$' "$tmp/out"
    echo 'Matched the ordered list of 243 open Norito statements.'
fi
