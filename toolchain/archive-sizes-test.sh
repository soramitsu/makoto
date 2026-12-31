#!/bin/sh
# Verify the complete enum lookup and every branch assignment before transferring equality or failure of the buffer length check.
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
    "$derive" archive-coverage-v139 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* sizes 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

inductive m_packet.T_Mode where
  | v_Tiny | v_Regular | v_Large
deriving DecidableEq

structure m_packet.T_Header where
  f_format : MakotoPkg.m_packet.T_Mode
  f_flags : Int
deriving DecidableEq

def m_packet.sf_required (x0_kind : MakotoPkg.m_packet.T_Mode) : Int :=
  match x0_kind with | MakotoPkg.m_packet.T_Mode.v_Tiny => (2 : Int) | MakotoPkg.m_packet.T_Mode.v_Regular => (3 : Int) | MakotoPkg.m_packet.T_Mode.v_Large => (17 : Int)

end MakotoPkg
'
defs=$base
source="∀ (x0_header : MakotoPkg.m_packet.T_Header) (x0_buffer : List Int) (x0_after : List Int) (x0_mode : MakotoPkg.m_packet.T_Mode) (x0_short : Int) (x0_medium : Int) (x0_large : Int) (x0_decision : Int) (x0_width : Int) (x0_length : Int) (x0_rejected : Bool),
  (h1 : x0_mode = x0_header.f_format) →
  (h2 : (x0_mode = MakotoPkg.m_packet.T_Mode.v_Tiny) → (x0_short = (2 : Int))) →
  (h3 : (x0_mode = MakotoPkg.m_packet.T_Mode.v_Regular) → (x0_medium = (3 : Int))) →
  (h4 : (x0_mode = MakotoPkg.m_packet.T_Mode.v_Large) → (x0_large = (17 : Int))) →
  (h5 : (x0_mode = MakotoPkg.m_packet.T_Mode.v_Tiny) → (x0_decision = x0_short)) →
  (h6 : (x0_mode = MakotoPkg.m_packet.T_Mode.v_Regular) → (x0_decision = x0_medium)) →
  (h7 : (x0_mode = MakotoPkg.m_packet.T_Mode.v_Large) → (x0_decision = x0_large)) →
  (h8 : x0_width = x0_decision) →
  (h9 : x0_length = (Makoto.Seq.len x0_buffer)) →
  (h10 : x0_rejected = (decide (x0_length ≠ x0_width))) →"
small="$source
  (h11 : x0_rejected = true) →
  (false = true) ↔ ((Makoto.Seq.len x0_buffer) = (MakotoPkg.m_packet.sf_required x0_header.f_format))"
fits="$source
  (h11 : x0_rejected = false) →
  (h12 : (Makoto.Seq.len x0_after) = (Makoto.Seq.len x0_buffer)) →
  (true = true) ↔ ((Makoto.Seq.len x0_after) = (MakotoPkg.m_packet.sf_required x0_header.f_format))"
claim 0 small "$small"
claim 0 fits "$fits"
mutate() {
    changed=$(printf '%s\n' "$2" | sed "$3")
    [ "$changed" != "$2" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate disconnected "$small" '/(h1 /d'
mutate wrong_item "$small" '/(h2 /s/2 : Int/3 : Int/'
mutate omitted "$small" '/(h3 /d'
mutate duplicate "$small" '/(h4 /s/Large/Regular/'
mutate other_result "$small" '/(h5 /s/x0_short/x0_large/'
mutate missing_arm "$small" '/(h7 /d'
mutate wrong_width "$small" '/(h8 /s/x0_decision/x0_short/'
mutate wrong_buffer "$small" '/(h9 /s/x0_buffer/x0_after/'
mutate compare "$small" '/(h10 /s/≠/=/'
mutate accepted "$small" '/(h11 /s/true/false/'
mutate disconnected_field "$small" 's/f_format/f_flags/g'
mutate rejected "$fits" '/(h11 /s/false/true/'
mutate missing_length "$fits" '/(h12 /d'
mutate changed_size "$fits" '/(h12 /s/x0_buffer/x0_after/'
mutate undeclared "$fits" 's/sf_required/sf_other/g'
bad_schema() {
    defs=$(printf '%s\n' "$base" | sed "$2")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$fits"
    defs=$base
}
bad_schema extra '/^  |/s/Large/Large | v_Other/'
bad_schema duplicate '/^  |/s/Regular/Tiny/'
bad_schema wrong_type 's/f_format : MakotoPkg.m_packet.T_Mode/f_format : Int/'
bad_schema field 's/f_flags/f_format/'
bad_schema result 's/17 : Int/18 : Int/'
bad_schema selector 's/match x0_kind/match x0_other/'
bad_schema missing_case '/match x0_kind/s/ | MakotoPkg.m_packet.T_Mode.v_Large.*//'
bad_schema mixed '/match x0_kind/s/v_Regular/v_Tiny/'
bad_schema wildcard '/match x0_kind/s/MakotoPkg.m_packet.T_Mode.v_Large/_/'
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Enumerated sizes controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = fdc04aadf19d3db524d416bedfb4d92ac61d1af15d2826ffb5c0dd13581aae1b ]
    grep -q '^total 2804 .* sizes 2 open 29$' "$tmp/out"
    echo 'Matched the ordered list of 29 open Norito statements.'
fi
