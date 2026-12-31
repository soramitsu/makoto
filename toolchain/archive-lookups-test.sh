#!/bin/sh
# Check the selected record and equivalence of reads at a verified index.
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
    "$derive" archive-coverage-v55 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* lookups 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

structure m_test.T_Cell where
  f_data : Int
  f_at : Int
deriving DecidableEq
instance : Inhabited MakotoPkg.m_test.T_Cell :=
  ⟨({ f_data := (0 : Int), f_at := (0 : Int) } : MakotoPkg.m_test.T_Cell)⟩

def m_test.sf_fetch (x0_src : List Int) (x0_at : Int) (x0_k : Int) : Int :=
  ((Makoto.Seq.get x0_src x0_at) + x0_k)

end MakotoPkg
'
defs=$base
cell='MakotoPkg.m_test.T_Cell'
vars="∀ (x0_src : List Int) (x0_dst : List Int) (x0_offset : Int) (x0_i : Int) (x0_n : Int) (x0_out : Option $cell) (x0_record : $cell) (x0_x : Bool) (x0_y : Bool),"
returned="(h4 : x0_record = ({ f_data := x0_n, f_at := x0_offset } : $cell)) →
  (h5 : x0_out = (some x0_record)) →
  match x0_out with | some b8_item =>"
direct="$vars
  (h1 : x0_i = (x0_offset + (2 : Int))) →
  (h2 : x0_n = (MakotoPkg.m_test.sf_fetch x0_src x0_i (6 : Int))) →
  $returned ((b8_item.f_at = x0_offset) ∧ (b8_item.f_data = (MakotoPkg.m_test.sf_fetch x0_src (x0_offset + (2 : Int)) (6 : Int)))) | none => False"
claim 0 direct "$direct"
claim 3 different_field "$(printf '%s' "$direct" | sed 's/b8_item.f_data/b8_item.f_at/')"
claim 3 missing_sum "$(printf '%s' "$direct" | sed '/(h1 :/d')"
claim 3 different_offset "$(printf '%s' "$direct" | sed '/(h1 :/s/2 : Int/1 : Int/')"
claim 3 different_argument "$(printf '%s' "$direct" | sed '/(h2 :/s/6 : Int/7 : Int/')"
claim 3 different_buffer "$(printf '%s' "$direct" | sed '/(h2 :/s/x0_src/x0_dst/')"
claim 3 no_payload "$(printf '%s' "$direct" | sed '/(h5 :/d')"
claim 3 wrong_type "$(printf '%s' "$direct" | sed 's/Option MakotoPkg.m_test.T_Cell/Option Int/')"
guarded="$vars
  (h1 : (x0_x = false) → (x0_i = x0_offset)) →
  (h2 : (x0_x = false) → (x0_n = (Makoto.Seq.get x0_src x0_i))) →
  (h3 : x0_x = false) →
  $returned ((b8_item.f_at = x0_offset) ∧ (b8_item.f_data = (Makoto.Seq.get x0_src x0_offset))) | none => False"
claim 0 guarded "$guarded"
claim 3 inactive "$(printf '%s' "$guarded" | sed 's/h3 : x0_x = false/h3 : x0_x = true/')"
claim 3 missing_guard "$(printf '%s' "$guarded" | sed '/(h3 :/d')"
claim 3 unrelated_guard "$(printf '%s' "$guarded" | sed '/(h1 :/s/x0_x/x0_y/')"
claim 3 opposite_guard "$(printf '%s' "$guarded" | sed '/(h1 :/s/false/true/')"
claim 3 not_an_alias "$(printf '%s' "$guarded" | sed '/(h1 :/s/x0_i = x0_offset/(x0_i = x0_offset) ∨ (x0_y = true)/')"
defs=$(printf '%s' "$base" | sed 's/^  f_at : Int$/  f_other : Int/')
defs="$defs
"
claim 3 changed_type "$guarded"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Record lookup controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 70114c4c8dd4d8e6dea412cb0b2ff9ef1d4d6a86651b4b957d2656f205e46d05 ]
    grep -q '^total 2804 .* open 258$' "$tmp/out"
    echo 'Matched the ordered list of 258 open Norito statements.'
fi
