#!/bin/sh
# Unfold the guarded digit predicate at a proven nonempty interval.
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
    "$derive" archive-coverage-v40 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* stripes 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

def m_sample.sf_tokens (x0_data : List Int) (x0_at : Int) (x0_n : Int) (x0_radix : Int) (x0_marker : Int) (x0_value : Int) : Prop :=
  @dite Prop ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((x0_radix > (0 : Int)) ∧ (x0_n ≥ (0 : Int))) ∧ ((0 : Int) ≤ x0_at)) ∧ ((x0_at + x0_n) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then True else (if c2 : (Makoto.Seq.get x0_data x0_at) = (x0_marker + (x0_value % x0_radix)) then (MakotoPkg.m_sample.sf_tokens x0_data (x0_at + (1 : Int)) (x0_n - (1 : Int)) x0_radix x0_marker (x0_value / x0_radix)) else False)) (fun g0 => False)
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
defs=$base
vars='∀ (x0_data : List Int) (x1_data : List Int) (x0_at : Int) (x0_n : Int) (x0_value : Int) (x0_radix : Int) (x0_marker : Int),
  '
fact='MakotoPkg.m_sample.sf_tokens x0_data x0_at x0_n x0_radix x0_marker x0_value'
premise="$vars(h1 : $fact) →
  (h2 : ¬(x0_n = (0 : Int))) →
  "
first='(Makoto.Seq.get x0_data x0_at) = (x0_marker + (x0_value % x0_radix))'
rest='MakotoPkg.m_sample.sf_tokens x0_data (x0_at + (1 : Int)) (x0_n - (1 : Int)) x0_radix x0_marker (x0_value / x0_radix)'
equal='(h3 : ∀ b0_i : Int, ((x0_at ≤ b0_i) ∧ (b0_i < (x0_at + x0_n))) → ((Makoto.Seq.get x0_data b0_i) = (Makoto.Seq.get x1_data b0_i))) →
  '
copied='(Makoto.Seq.get x1_data x0_at) = (x0_marker + (x0_value % x0_radix))'
claim 0 head "$premise$first"
claim 0 tail "$premise$rest"
claim 0 shared "$premise(h4 : (0 : Int) < x0_n) →
  $equal$copied"
claim 3 no-nonzero "$vars(h1 : $fact) →
  $first"
claim 3 wrong-copy "$premise$copied"
claim 3 empty-range "$premise(h4 : (0 : Int) < x0_n) →
  $(printf '%s' "$equal" | sed 's/x0_at + x0_n/x0_at + (0 : Int)/')$copied"
claim 3 false-premise "$vars(h1 : (false = true) → ($fact)) →
  (h2 : ¬(x0_n = (0 : Int))) →
  $first"
claim 3 wrong-radix "$premise$(printf '%s' "$rest" | sed 's@/ x0_radix@/ x0_marker@')"
claim 3 wrong-length "$premise$(printf '%s' "$rest" | sed 's/x0_n - (1/x0_n - (2/')"
claim 3 wrong-step "$premise$(printf '%s' "$rest" | sed 's/x0_at + (1/x0_at + (2/')"
claim 3 wrong-marker "$premise$(printf '%s' "$first" | sed 's/x0_marker/x0_radix/')"
defs=$(printf '%s' "$base" | sed 's/(x0_value % x0_radix)/(x0_value % x0_marker)/')
defs="$defs
"
claim 3 changed-test "$premise$first"
defs=$(printf '%s' "$base" | sed 's/(x0_n - (1 : Int))/x0_n/')
defs="$defs
"
claim 3 nondecreasing "$premise$rest"
defs=$(printf '%s' "$base" | sed 's/fun g0 => False/fun g0 => True/')
defs="$defs
"
claim 3 outside "$premise$first"
defs=$(printf '%s' "$base" | sed 's/else False/else True/')
defs="$defs
"
claim 3 mismatch "$premise$rest"
defs=$(printf '%s' "$base" | sed 's/x0_marker/x0_radix/g')
defs="$defs
"
claim 3 duplicate-formal "$premise$first"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Digit predicate controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = b4aa5460628a9e174a3cd00d09e7bf44e38d390091071a29040e7bf5629ec0a8 ]
    grep -q '^total 2804 .* open 317$' "$tmp/out"
    echo 'Matched the ordered list of 317 open Norito statements.'
fi
