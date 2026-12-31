#!/bin/sh
# Check unit increments, a positive literal modulus and the exact reset and continuation arms for scalar counters.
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
    "$derive" archive-coverage-v137 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* wrapping 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

structure m_buffer.T_Position where
  f_origin : Int
  f_ignored : Int
  f_full : Bool
deriving DecidableEq

end MakotoPkg
'
defs=$base
counter="∀ (x0_state : MakotoPkg.m_buffer.T_Position) (x0_before : Int) (x0_after : Int) (x0_offset : Int) (x0_alias : Int) (x0_added : Int) (x0_increment : Int) (x0_ready : Bool) (x0_reset : Int) (x0_out : Int) (x0_index : Int) (x0_sum : Int) (x0_data : List Int) (x0_block : List Int) (x0_buffer : List Int) (x0_byte : Int) (x0_state_after : List Int) (x0_saved : List Int) (x0_index2 : Int),
  (h1 : x0_offset = ((x0_state.f_origin + x0_before) % (17 : Int))) →
  (h2 : x0_alias = x0_offset) →
  (h3 : x0_added = (x0_alias + (1 : Int))) →
  (h4 : x0_increment = x0_added) →
  (h5 : x0_ready = (decide (x0_increment = (17 : Int)))) →
  (h6 : (x0_ready = true) → (x0_reset = (0 : Int))) →
  (h7 : (x0_ready = true) → (x0_out = x0_reset)) →
  (h8 : (x0_ready = false) → (x0_out = x0_increment)) →
  (h9 : x0_index = x0_before) →
  (h10 : x0_sum = (x0_index + (1 : Int))) →
  (h11 : x0_after = x0_sum) →
  (h12 : ((0 : Int) ≤ x0_before) ∧ (x0_before ≤ (18446744073709551615 : Int))) →
  (h13 : ((0 : Int) ≤ x0_offset) ∧ (x0_offset ≤ (18446744073709551615 : Int))) →
  (h14 : ((0 : Int) ≤ x0_alias) ∧ (x0_alias ≤ (18446744073709551615 : Int))) →
  (h15 : ((0 : Int) ≤ x0_added) ∧ (x0_added ≤ (18446744073709551615 : Int))) →
  (h16 : ((0 : Int) ≤ x0_increment) ∧ (x0_increment ≤ (18446744073709551615 : Int))) →
  (h17 : ((0 : Int) ≤ x0_reset) ∧ (x0_reset ≤ (18446744073709551615 : Int))) →
  (h18 : ((0 : Int) ≤ x0_out) ∧ (x0_out ≤ (18446744073709551615 : Int))) →
  (h19 : ((0 : Int) ≤ x0_index) ∧ (x0_index ≤ (18446744073709551615 : Int))) →
  (h20 : ((0 : Int) ≤ x0_sum) ∧ (x0_sum ≤ (18446744073709551615 : Int))) →
  (h21 : ((0 : Int) ≤ x0_after) ∧ (x0_after ≤ (18446744073709551615 : Int))) →
  (h22 : (x0_ready = true) ∨ (x0_ready = false)) →
  (h23 : x0_before < (Makoto.Seq.len x0_data)) →
  (h24 : (x0_after ≤ (Makoto.Seq.len x0_data)) ∧ (x0_out < (17 : Int))) →
  (h25 : (Makoto.Seq.len x0_block) = (17 : Int)) →
  (h26 : x0_offset < (Makoto.Seq.len x0_block)) →
  (h27 : x0_index2 = x0_before) →
  (h28 : x0_index2 < (Makoto.Seq.len x0_data)) →
  (h29 : x0_byte = (Makoto.Seq.get x0_data x0_index2)) →
  (h30 : ((0 : Int) ≤ x0_byte) ∧ (x0_byte ≤ (255 : Int))) →
  (h31 : x0_buffer = (Makoto.Seq.update x0_block x0_offset x0_byte)) →
  (h32 : (x0_ready = true) → (x0_saved = x0_buffer)) →
  (h33 : (x0_ready = true) → (x0_state_after = x0_saved)) →
  (h34 : (x0_ready = false) → (x0_state_after = x0_block)) →
  x0_out = ((x0_state.f_origin + x0_after) % (17 : Int))"
claim 0 counter "$counter"
wide=$(printf '%s\n' "$counter" | sed 's/17 : Int/67108864 : Int/g')
claim 0 wide "$wide"
scalar=$(printf '%s\n' "$counter" | sed 's/MakotoPkg.m_buffer.T_Position/Int) (x0_initial : MakotoPkg.m_buffer.T_Position/; s/x0_state.f_origin/x0_state/g')
scalar=$(printf '%s\n' "$scalar" | sed '/(h34 /a\
  (h35 : x0_state = x0_initial.f_origin) →
')
claim 0 scalar "$scalar"
mutate() {
    changed=$(printf '%s\n' "$counter" | sed "$2")
    [ "$changed" != "$counter" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate no_invariant '/(h1 /d'
mutate changed_base '/(h1 /s/f_origin/f_ignored/'
mutate different_width '/(h1 /s/17 : Int/11 : Int/'
mutate alias '/(h2 /d'
mutate delta '/(h3 /s/1 : Int/2 : Int/'
mutate cutoff '/(h5 /s/17 : Int/16 : Int/'
mutate zero '/(h6 /s/0 : Int/1 : Int/'
mutate no_reset '/(h7 /d'
mutate other '/(h8 /d'
mutate origin '/(h9 /s/x0_before/x0_offset/'
mutate step '/(h10 /s/1 : Int/2 : Int/'
mutate disconnected '/(h11 /d'
mutate field 's/f_origin/f_unknown/g'
mutate wrong_type 's/x0_before : Int/x0_before : Bool/'
mutate modulus '/(h2[456] /!s/17 : Int/0 : Int/g'
mutate bounds 's/17 : Int/67108865 : Int/g'
mutate signed '/(h2[456] /!s/17 : Int/-17 : Int/g'
bad_schema() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$counter"
    defs=$base
}
bad_schema invalid 's/f_origin : Int/f_origin : Bool/'
bad_schema duplicate 's/f_ignored/f_origin/'
bad_schema field_missing '/f_origin/d'
bad_schema truncated '/deriving DecidableEq/d'
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Wrapping counters controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 585a4c6b846d762178e06740624834554f26bacc0f54ac4c53b86bcd0439be90 ]
    grep -q '^total 2804 .* wrapping 2 open 36$' "$tmp/out"
    echo 'Matched the ordered list of 36 open Norito statements.'
fi
