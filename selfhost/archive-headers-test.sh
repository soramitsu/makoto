#!/bin/sh
# Check a literal prefix, a conditional byte and subsequent writes.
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
    "$derive" archive-coverage-v60 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* headers 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

def m_sample.sf_span (x0_before : List Int) (x0_after : List Int) (x0_at : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_at) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

def m_sample.sf_header (x0_bytes : List Int) : Prop :=
  (((Makoto.Seq.len x0_bytes) ≥ (8 : Int)) ∧ ((Makoto.Seq.get x0_bytes (0 : Int)) = (42 : Int))) ∧ ((Makoto.Seq.get x0_bytes (1 : Int)) = (99 : Int))

end MakotoPkg
'
defs=$base
header='MakotoPkg.m_sample.sf_header'
flag='(if x0_flag = true then (7 : Int) else (0 : Int))'
vars='∀ (x0_data : List Int) (x0_tmp : List Int) (x0_p : Int) (x0_prev : List Int) (x0_dst : List Int) (x0_flag : Bool) (x0_i : Int) (x0_j : Int) (x0_n : Int) (x0_v : Int) (x0_out : Option Int),'
write='(h4 : (x0_flag = true) → (x0_v = (7 : Int))) →
  (h5 : (x0_flag = false) → (x0_v = (0 : Int))) →
  (h6 : x0_dst = (Makoto.Seq.update x0_prev x0_j x0_v)) →'
marker="($header x0_dst) ∧ ((Makoto.Seq.get x0_dst (2 : Int)) = $flag)"
initial="$vars
  (h1 : x0_i = (0 : Int)) →
  (h2 : x0_i < (Makoto.Seq.len x0_data)) →
  (h3 : x0_tmp = (Makoto.Seq.update x0_data x0_i (42 : Int))) →
  (h9 : x0_p = (1 : Int)) →
  (h10 : x0_p < (Makoto.Seq.len x0_tmp)) →
  (h11 : x0_prev = (Makoto.Seq.update x0_tmp x0_p (99 : Int))) →
  $write
  (h7 : x0_j = (2 : Int)) →
  (h8 : (8 : Int) ≤ (Makoto.Seq.len x0_data)) →
  $marker"
claim 0 initial "$initial"
claim 3 changed_prefix "$(printf '%s' "$initial" | sed '/(h3 :/s/42 : Int/24 : Int/')"
claim 3 wrong_marker "$(printf '%s' "$initial" | sed '/(h4 :/s/7 : Int/0 : Int/')"
claim 3 too_short "$(printf '%s' "$initial" | sed '/(h8 :/s/8 : Int/7 : Int/')"
claim 3 wrong_position "$(printf '%s' "$initial" | sed '/(h7 :/s/2 : Int/1 : Int/')"
claim 3 no_marker "$(printf '%s' "$initial" | sed '/(h6 :/d')"
preserved="$vars
  (h1 : ($header x0_prev) ∧ ((Makoto.Seq.get x0_prev (2 : Int)) = $flag)) →
  (h2 : x0_j ≥ (3 : Int)) →
  (h3 : x0_dst = (Makoto.Seq.update x0_prev x0_j x0_v)) →
  $marker"
claim 0 preserved "$preserved"
claim 3 overlap "$(printf '%s' "$preserved" | sed '/(h2 :/s/3 : Int/2 : Int/')"
claim 3 other_input "$(printf '%s' "$preserved" | sed '/(h3 :/s/x0_prev/x0_data/')"
claim 3 no_previous "$(printf '%s' "$preserved" | sed '/(h1 :/d')"
claim 3 stale_value "$(printf '%s' "$preserved" | sed '/(h1 :/s/7 : Int/6 : Int/')"
one="$vars
  (h1 : ((0 : Int) ≤ x0_j) ∧ (x0_j < (Makoto.Seq.len x0_prev))) →
  (h2 : x0_n = (x0_j + (1 : Int))) →
  (h3 : x0_out = (some x0_n)) →
  $write
  match x0_out with | some b2_n => (((MakotoPkg.m_sample.sf_span x0_prev x0_dst x0_j b2_n) ∧ (b2_n = (x0_j + (1 : Int)))) ∧ ((Makoto.Seq.get x0_dst x0_j) = $flag)) | none => False"
claim 0 one "$one"
claim 3 wrong_endpoint "$(printf '%s' "$one" | sed '/(h2 :/s/1 : Int/2 : Int/')"
claim 3 wrong_condition "$(printf '%s' "$one" | sed '/(h5 :/s/false/true/')"
claim 3 no_lower_bound "$(printf '%s' "$one" | sed '/(h1 :/s/0 : Int/-1 : Int/')"
claim 3 wrong_frame "$(printf '%s' "$one" | sed 's/sf_span x0_prev/sf_span x0_data/')"
defs=$(printf '%s' "$base" | sed 's/42 : Int/19 : Int/')
defs="$defs
"
claim 3 changed_prefix_definition "$initial"
defs=$(printf '%s' "$base" | sed 's/x0_bytes (0 : Int)/x0_bytes (3 : Int)/')
defs="$defs
"
claim 3 later_observation "$preserved"
defs=$(printf '%s' "$base" | sed 's/≥/≤/g')
defs="$defs
"
claim 3 changed_frame "$one"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Header preservation controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = d19db1d7e0f8d7ab66ef3f297e1e997a9393bf54cea5ffb73c68112c880ae434 ]
    grep -q '^total 2804 .* open 240$' "$tmp/out"
    echo 'Matched the ordered list of 240 open Norito statements.'
fi
