#!/bin/sh
# Congruent calls require the same function and equal arguments in every position.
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
    "$derive" archive-coverage-v26 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* agreements 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

def m_sample.sf_change (x0_s : List Int) (x0_i : Int) (x0_n : Int) : List Int :=
  Makoto.Seq.update x0_s x0_i x0_n

def m_sample.sf_keep (x0_s : List Int) (x0_i : Int) (x0_n : Int) : List Int :=
  x0_s

def m_sample.sf_measure (x0_s : List Int) : Int :=
  Makoto.Seq.len x0_s

end MakotoPkg
'
defs=$base
loop='∀ (x0_s : List Int) (x0_n : Int) (x0_i : Int) (x0_t : List Int),
  (h1 : x0_i ≤ (3 : Int)) →
  (h2 : x0_t = (MakotoPkg.m_sample.sf_change x0_s x0_i x0_n)) →
  (h3 : x0_i ≥ (3 : Int)) →
  x0_t = (MakotoPkg.m_sample.sf_change x0_s (3 : Int) x0_n)'
claim 0 loop "$loop"
change() {
    claim 3 "$1" "$(printf '%s\n' "$2" | sed "$3")"
}
change missing-bound "$loop" '/h3 :/s/≥/≤/'
change conditional "$loop" '/h2 :/s/h2 : /h2 : False → /'
change different "$loop" "\$s/sf_change/sf_keep/"
change swapped "$loop" "\$s/(3 : Int) x0_n/x0_n (3 : Int)/"
change missing "$loop" "\$s/) x0_n)/))/"
change extra "$loop" "\$s/x0_n)/x0_n x0_n)/"
nested='∀ (x0_s : List Int) (x0_v : Int) (x0_t : List Int) (cr0 : Int) (t0_0 : Int),
  (h1 : x0_t = (MakotoPkg.m_sample.sf_change x0_s (0 : Int) x0_v)) →
  (h2 : cr0 = (MakotoPkg.m_sample.sf_measure x0_t)) →
  (h3 : t0_0 = cr0) →
  t0_0 = (MakotoPkg.m_sample.sf_measure (MakotoPkg.m_sample.sf_change x0_s (0 : Int) x0_v))'
claim 0 nested "$nested"
change missing-link "$nested" '/h3 :/s/= cr0/= x0_v/'
change cycle "$nested" '/h2 :/s/cr0 = .*/cr0 = t0_0) →/'
full='∀ (x0_s : List Int) (x0_end : Int) (x0_n : Int),
  (h1 : x0_end = (Makoto.Seq.len x0_s)) →
  (h2 : x0_n = (MakotoPkg.m_sample.sf_measure (Makoto.Seq.subrange x0_s (0 : Int) x0_end))) →
  x0_n = (MakotoPkg.m_sample.sf_measure x0_s)'
claim 0 full "$full"
change shifted "$full" '/h2 :/s/(0 : Int)/(1 : Int)/'
change partial "$full" '/h1 :/s/ = / ≤ /'
slice='∀ (x0_src : List Int) (x0_out : List Int) (x0_end : Int) (x0_n : Int),
  (h1 : x0_end = (Makoto.Seq.len x0_out)) →
  (h2 : x0_n = x0_end) →
  (h3 : (Makoto.Seq.subrange x0_out (0 : Int) x0_end) = (Makoto.Seq.subrange x0_src (0 : Int) x0_end)) →
  x0_out = (Makoto.Seq.subrange x0_src (0 : Int) x0_n)'
claim 0 prefix "$slice"
change short "$slice" '/h1 :/s/ = / ≤ /'
change wrong-upper "$slice" '/h2 :/s/ = / ≤ /'
change wrong-lower "$slice" '/h3 :/s/x0_out (0 : Int)/x0_out (1 : Int)/'
defs=$(printf '%s' "$base" | sed 's/def m_sample.sf_keep/def m_sample.sf_change/')
defs="$defs
"
claim 3 duplicate "$loop"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Application congruence controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 32ebde455c0d821ddf62d4f84b0cd7c43fc390e9aa458530d3cac4a4efcc0ffa ]
    grep -q '^total 2804 .* open 434$' "$tmp/out"
    echo 'Matched the ordered list of 434 open Norito statements.'
fi
