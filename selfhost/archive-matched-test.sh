#!/bin/sh
# Check congruence of calls with one proven index equality.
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
    "$derive" archive-coverage-v56 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* matched 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

def m_test.sf_mark (x0_data : List Int) (x0_left : Int) (x0_right : Int) : Prop :=
  ∀ b0_k : Int, ((x0_left ≤ b0_k) ∧ (b0_k < x0_right)) → ((Makoto.Seq.get x0_data b0_k) = (28 : Int))

end MakotoPkg
'
defs=$base
head='∀ (x0_data : List Int) (x0_copy : List Int) (x0_at : Int) (x0_idx : Int) (x0_next : Int) (x0_flag : Bool) (x0_cursor : Option Int),
  (h0 : x0_cursor = (some x0_idx)) →
  (h1 : (x0_cursor = (some x0_idx)) → (x0_next = (x0_idx + (1 : Int)))) →'
call='MakotoPkg.m_test.sf_mark x0_data x0_at'
shifted="$head
  (h2 : $call ((x0_idx - x0_at) + (1 : Int))) →
  $call (x0_next - x0_at)"
claim 0 shifted "$shifted"
claim 3 unequal "$(printf '%s' "$shifted" | sed '/(h1 :/s/1 : Int/2 : Int/')"
claim 3 missing "$(printf '%s' "$shifted" | sed '/(h1 :/d')"
claim 3 different_buffer "$(printf '%s' "$shifted" | sed '/(h2 :/s/x0_data/x0_copy/')"
claim 3 second_difference "$(printf '%s' "$shifted" | sed '/(h2 :/s/x0_data x0_at/x0_data x0_idx/')"
claim 3 unconfirmed "$(printf '%s' "$shifted" | sed '/(h2 :/s/h2 : /h2 : (x0_flag = true) → /')"
guarded="$head
  (h2 : $call ((x0_idx - x0_at) + (1 : Int))) →
  (h3 : (x0_flag = true) → (x0_next = (Makoto.Seq.len x0_data))) →
  (h4 : x0_flag = true) →
  $call ((Makoto.Seq.len x0_data) - x0_at)"
claim 0 length "$guarded"
claim 3 wrong_length "$(printf '%s' "$guarded" | sed '/(h3 :/s/x0_data/x0_copy/')"
claim 3 opposite "$(printf '%s' "$guarded" | sed '/(h4 :/s/true/false/')"
claim 3 missing_result "$(printf '%s' "$guarded" | sed '/(h4 :/d')"
claim 3 another_scope "$(printf '%s' "$shifted" | sed 's/^  MakotoPkg/  ∀ x0_next : Int, MakotoPkg/')"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Argument equality controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 933b6a3bc2826167a42fcc0810f516d1e45cb65219af289d6024bf3d7eff6a0a ]
    grep -q '^total 2804 .* open 255$' "$tmp/out"
    echo 'Matched the ordered list of 255 open Norito statements.'
fi
