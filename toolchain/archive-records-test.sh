#!/bin/sh
# Record facts retain declaration order, field sorts and all enclosing guards.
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
    "$derive" archive-coverage-v27 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* records 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

inductive m_sample.T_Kind where
  | v_Up | v_Down
deriving DecidableEq

structure m_sample.T_Record where
  f_n : Int
  f_ok : Bool
  f_pos : Int
  f_kind : MakotoPkg.m_sample.T_Kind
deriving DecidableEq

structure m_sample.T_Other where
  f_n : Int
  f_ok : Bool
  f_pos : Int
  f_kind : MakotoPkg.m_sample.T_Kind
deriving DecidableEq

end MakotoPkg
'
defs=$base
direct='∀ (x0_n : Int) (x0_ok : Bool) (x0_pos : Int) (x0_kind : MakotoPkg.m_sample.T_Kind) (t0_0 : MakotoPkg.m_sample.T_Record),
  (h1 : t0_0 = ({ f_n := x0_n, f_ok := x0_ok, f_pos := x0_pos, f_kind := x0_kind } : MakotoPkg.m_sample.T_Record)) →
  (t0_0.f_n = x0_n) ∧ (((t0_0.f_ok = true) ↔ (x0_ok = true)) ∧ ((t0_0.f_pos = x0_pos) ∧ (t0_0.f_kind = x0_kind)))'
claim 0 constructor "$direct"
change() {
    claim 3 "$1" "$(printf '%s\n' "$2" | sed "$3")"
}
change wrong-field "$direct" "\$s/t0_0.f_pos/t0_0.f_n/"
change opposite "$direct" "\$s/x0_ok = true/x0_ok = false/"
change wrong-value "$direct" '/h1 :/s/f_n := x0_n/f_n := x0_pos/'
change missing "$direct" '/h1 :/s/, f_ok := x0_ok//'
change duplicate "$direct" '/h1 :/s/f_pos :=/f_n :=/'
change wrong-sort "$direct" '/h1 :/s/T_Record/T_Other/'
change conditional "$direct" '/h1 :/s/h1 : /h1 : False → /'
update='∀ (x0_a : Bool) (x0_b : Bool) (x0_s : MakotoPkg.m_sample.T_Record) (x1_s : MakotoPkg.m_sample.T_Record) (x2_s : MakotoPkg.m_sample.T_Record),
  (h1 : (x0_a = true) → ((x0_b = false) → (x1_s = ({ x0_s with f_ok := true })))) →
  (h2 : (x0_a = true) → (x2_s = x1_s)) →
  (h3 : x0_a = true) →
  (h4 : x0_b = false) →
  (x2_s.f_ok = true) ∧ ((x2_s.f_n = x0_s.f_n) ∧ (x2_s.f_pos = x0_s.f_pos))'
claim 0 guarded "$update"
change outer-guard "$update" '/h1 :/s/x0_a = true/x0_a = false/'
change inner-guard "$update" '/h1 :/s/x0_b = false/x0_b = true/'
change assignment "$update" '/h1 :/s/f_ok := true/f_ok := false/'
change alias "$update" '/h2 :/s/x2_s = x1_s/x2_s = x0_s/'
change updated-field "$update" '/h1 :/s/f_ok := true/f_n := (4 : Int)/'
change disjunction "$update" '/h2 :/s/(x0_a = true) →/True ∨/'
defs=$(printf '%s' "$base" | sed 's/structure m_sample.T_Other/structure m_sample.T_Record/')
defs="$defs
"
claim 3 duplicated-type "$direct"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Record projection controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 39aa5d8bc328991e9bc1901084f1b8a4138b3dc308faff0c031d9e876b4964ed ]
    grep -q '^total 2804 .* open 424$' "$tmp/out"
    echo 'Matched the ordered list of 424 open Norito statements.'
fi
