#!/bin/sh
# A recursive base equation needs its domain, stopping test and complete result.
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
    "$derive" archive-coverage-v29 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* entries 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

def m_sample.sf_take (x0_src : List Int) (x0_n : Int) : List Int :=
  Makoto.Seq.subrange x0_src (0 : Int) x0_n

def m_sample.sf_steps (x0_src : List Int) (x0_n : Int) : List Int :=
  @dite (List Int) (((Makoto.Seq.len x0_src) = (2 : Int)) ∧ ((0 : Int) ≤ x0_n)) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then x0_src else (MakotoPkg.m_sample.sf_steps x0_src (x0_n - (1 : Int)))) (fun g0 => ([] : List Int))
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_sample.sf_prefix (x0_src : List Int) (x0_n : Int) : List Int :=
  @dite (List Int) (((Makoto.Seq.len x0_src) = (2 : Int)) ∧ ((2 : Int) ≤ x0_n)) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (2 : Int) then (MakotoPkg.m_sample.sf_take x0_src (2 : Int)) else (MakotoPkg.m_sample.sf_prefix x0_src (x0_n - (1 : Int)))) (fun g0 => ([] : List Int))
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
defs=$base
direct='∀ (x0_values : List Int) (x0_first : Int) (x0_second : Int) (x0_i : Int),
  (h1 : (Makoto.Seq.len x0_values) = (2 : Int)) →
  (h2 : x0_i = (0 : Int)) →
  (h3 : x0_first = (Makoto.Seq.get x0_values x0_i)) →
  (h4 : x0_second = (Makoto.Seq.get x0_values (1 : Int))) →
  ([x0_first, x0_second] : List Int) = (MakotoPkg.m_sample.sf_steps x0_values x0_i)'
apply='∀ (x0_src : List Int) (x0_i : Int) (x0_data : List Int) (x0_result : List Int),
  (h1 : (Makoto.Seq.len x0_src) = (2 : Int)) →
  (h2 : (2 : Int) ≤ x0_i) →
  (h3 : x0_i ≤ (2 : Int)) →
  (h4 : x0_result = (MakotoPkg.m_sample.sf_take x0_src x0_i)) →
  (h5 : x0_data = x0_src) →
  x0_result = (MakotoPkg.m_sample.sf_prefix x0_data x0_i)'
claim 0 entries "$direct"
claim 0 congruence "$apply"
claim 3 truncated "$(printf '%s' "$direct" | sed 's/, x0_second]/]/')"
claim 3 duplicate "$(printf '%s' "$direct" | sed 's/, x0_second]/, x0_first]/')"
claim 3 switched "$(printf '%s' "$direct" | sed 's/x0_first, x0_second/x0_second, x0_first/')"
claim 3 conditional "$(printf '%s' "$direct" | sed 's/h4 : /h4 : False → /')"
claim 3 length "$(printf '%s' "$direct" | sed 's/ = (2 : Int)/ = (3 : Int)/')"
claim 3 extra-step "$(printf '%s' "$apply" | sed 's/h3 : x0_i ≤ (2/h3 : x0_i ≤ (3/')"
claim 3 alias "$(printf '%s' "$apply" | sed 's/h5 : /h5 : False → /')"
defs=$(printf '%s\n' "$base" | sed 's/then x0_src else/then ([] : List Int) else/')
defs="$defs
"
claim 3 changed-return "$direct"
defs=$(printf '%s\n' "$base" | sed 's/len x0_src) = (2/len x0_src) = (3/g')
defs="$defs
"
claim 3 changed-domain "$apply"
defs=$(printf '%s\n' "$base" | sed 's/decreasing_by makoto_decreasing/decreasing_by other/g')
defs="$defs
"
claim 3 malformed-measure "$apply"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Recursive entry controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = d4149ddffbaaf186c2a2fef674811b10e6d6252fcd4ae659d050d4a2b783a2f0 ]
    grep -q '^total 2804 .* open 412$' "$tmp/out"
    echo 'Matched the ordered list of 412 open Norito statements.'
fi
