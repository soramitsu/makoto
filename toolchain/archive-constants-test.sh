#!/bin/sh
# Closed record constants preserve every member and the exact constructor type.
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
    "$derive" archive-coverage-v28 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* constants 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

inductive m_sample.T_Mode where
  | v_Low | v_High
deriving DecidableEq

structure m_sample.T_Set where
  f_words : List Int
  f_at : Int
  f_mode : MakotoPkg.m_sample.T_Mode
deriving DecidableEq

def m_sample.sf_initial : MakotoPkg.m_sample.T_Set :=
  ({ f_words := ([(256 : Int), (300 : Int)] : List Int), f_at := (1 : Int), f_mode := MakotoPkg.m_sample.T_Mode.v_High } : MakotoPkg.m_sample.T_Set)

def m_sample.sf_second : MakotoPkg.m_sample.T_Set :=
  ({ f_words := ([(256 : Int), (301 : Int)] : List Int), f_at := (1 : Int), f_mode := MakotoPkg.m_sample.T_Mode.v_High } : MakotoPkg.m_sample.T_Set)

def m_sample.sf_choose (x0_tag : MakotoPkg.m_sample.T_Mode) (x0_i : Int) : Int :=
  if x0_tag = MakotoPkg.m_sample.T_Mode.v_High then (Makoto.band (64 : Nat) false x0_i (7 : Int)) else (0 : Int)

end MakotoPkg
'
defs=$base
direct='∀ (x0_numbers : List Int) (x0_c : MakotoPkg.m_sample.T_Set),
  (h1 : x0_numbers = ([(256 : Int), (300 : Int)] : List Int)) →
  (h2 : x0_c = ({ f_words := x0_numbers, f_at := (1 : Int), f_mode := MakotoPkg.m_sample.T_Mode.v_High } : MakotoPkg.m_sample.T_Set)) →
  x0_c = MakotoPkg.m_sample.sf_initial'
different='¬(MakotoPkg.m_sample.sf_initial = MakotoPkg.m_sample.sf_second)'
project='(MakotoPkg.m_sample.sf_initial.f_mode) = MakotoPkg.m_sample.T_Mode.v_High'
computed='(MakotoPkg.m_sample.sf_initial.f_at) = (MakotoPkg.m_sample.sf_choose MakotoPkg.m_sample.T_Mode.v_High (9 : Int))'
claim 0 constructor "$direct"
claim 0 list-member "$different"
claim 0 projection "$project"
claim 0 evaluation "$computed"
claim 3 opposite "¬($computed)"
claim 3 wrong-call '(MakotoPkg.m_sample.sf_initial.f_at) = (MakotoPkg.m_sample.sf_choose MakotoPkg.m_sample.T_Mode.v_Low (9 : Int))'
claim 3 nonexistent '(MakotoPkg.m_sample.sf_initial.f_x) = (1 : Int)'
claim 3 same '¬(MakotoPkg.m_sample.sf_initial = MakotoPkg.m_sample.sf_initial)'
claim 3 conditional "$(printf '%s' "$direct" | sed 's/h1 : /h1 : False → /')"
claim 3 alias "$(printf '%s' "$direct" | sed 's/300/301/')"
flip() {
    defs=$(printf '%s' "$base" | sed "$2")
    defs="$defs
"
    claim 3 "$1" "$3"
}
flip same-member 's/301/300/' "$different"
flip first-member 's/256/255/g' "$direct"
flip duplicate 's/def m_sample.sf_second /def m_sample.sf_initial /' "$direct"
flip wrong-type 's/T_Set :=/T_Missing :=/' "$direct"
flip signed 's/(64 : Nat) false/(64 : Nat) true/' "$computed"
flip other-width 's/(64 : Nat)/(32 : Nat)/' "$computed"
flip wrong-tag 's/T_Mode.v_High then/T_Mode.v_Low then/' "$computed"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Constant record controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 3f80f151d986c2b6df76a0d828b555f2137b17384ea0717d3ddd7c21ca9cfa71 ]
    grep -q '^total 2804 .* open 417$' "$tmp/out"
    echo 'Matched the ordered list of 417 open Norito statements.'
fi
