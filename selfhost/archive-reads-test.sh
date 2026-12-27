#!/bin/sh
# An index equality under a guard applies only under that same guard.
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
    "$derive" archive-coverage-v32 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* reads 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

structure m_sample.T_Pair where
  f_offset : Int
deriving DecidableEq

def m_sample.sf_tag (x0_src : List Int) : Prop :=
  (Makoto.Seq.get x0_src (3 : Int)) = (9 : Int)

end MakotoPkg
'
defs=$base
direct='∀ (x0_data : List Int) (x0_flag : Bool) (x0_i : Int) (x0_byte : Int) (t1_0 : Option MakotoPkg.m_sample.T_Pair),
  (h1 : x0_flag = true) →
  (h2 : (x0_flag = true) → (x0_i = (3 : Int))) →
  (h3 : (x0_flag = true) → (x0_byte = (Makoto.Seq.get x0_data x0_i))) →
  (h4 : x0_byte = (9 : Int)) →
  (h5 : t1_0 = (none : Option MakotoPkg.m_sample.T_Pair)) →
  match t1_0 with | some b0_it => False | none => (MakotoPkg.m_sample.sf_tag x0_data)'
claim 0 guarded-read "$direct"
claim 3 opposite-guard "$(printf '%s' "$direct" | sed '/h2 : /s/ = true/ = false/')"
claim 3 missing-guard "$(printf '%s' "$direct" | sed '/h1 : /d')"
claim 3 wrong-index "$(printf '%s' "$direct" | sed 's/(3 : Int)/(4 : Int)/')"
claim 3 wrong-value "$(printf '%s' "$direct" | sed 's/(9 : Int)/(8 : Int)/')"
claim 3 wrong-carrier "$(printf '%s' "$direct" | sed '/h5 : /s/T_Pair/T_Tuple/')"
claim 3 unselected "$(printf '%s' "$direct" | sed '/h5 : /d')"
claim 3 extra-arm "$direct | none => False"
defs=$(printf '%s\n' "$base" | sed 's/(9 : Int)/(8 : Int)/')
defs="$defs
"
claim 3 changed-declaration "$direct"
defs=$(printf '%s\n' "$base" | sed 's/T_Pair/T_Missing/')
defs="$defs
"
claim 3 missing-carrier "$direct"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Guarded read controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 69f44e2f73101c0e566b1bc6f98c27381f96b088afd7f0b88f712c9d34b1f1fe ]
    grep -q '^total 2804 .* open 395$' "$tmp/out"
    echo 'Matched the ordered list of 395 open Norito statements.'
fi
