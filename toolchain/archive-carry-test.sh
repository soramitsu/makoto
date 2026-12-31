#!/bin/sh
# Check positional decoding and extension against every defining equation.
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
    "$derive" archive-coverage-v41 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* carries 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

def m_math.sf_power (x0_radix : Int) (x0_n : Int) : Int :=
  if g0 : (x0_radix > (0 : Int)) ∧ (x0_n ≥ (0 : Int)) then (if c1 : x0_n = (0 : Int) then (1 : Int) else (x0_radix * (MakotoPkg.m_math.sf_power x0_radix (x0_n - (1 : Int))))) else (0 : Int)
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_math.sf_span (x0_data : List Int) (x0_at : Int) (x0_n : Int) (x0_radix : Int) (x0_marker : Int) (x0_value : Int) : Prop :=
  @dite Prop ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((x0_radix > (0 : Int)) ∧ (x0_n ≥ (0 : Int))) ∧ ((0 : Int) ≤ x0_at)) ∧ ((x0_at + x0_n) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then True else (if c2 : (Makoto.Seq.get x0_data x0_at) = (x0_marker + (x0_value % x0_radix)) then (MakotoPkg.m_math.sf_span x0_data (x0_at + (1 : Int)) (x0_n - (1 : Int)) x0_radix x0_marker (x0_value / x0_radix)) else False)) (fun g0 => False)
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_math.sf_read (x0_data : List Int) (x0_at : Int) (x0_width : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_width)) ∧ ((x0_at + x0_width) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_width = (0 : Int) then (0 : Int) else ((Makoto.Seq.get x0_data x0_at) + ((10 : Int) * (MakotoPkg.m_math.sf_read x0_data (x0_at + (1 : Int)) (x0_width - (1 : Int)))))) (fun g0 => (0 : Int))
termination_by (x0_width + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
defs=$base
decode='∀ (x0_data : List Int) (x0_at : Int) (x0_n : Int) (x0_v : Int),
  (h1 : ((0 : Int) ≤ x0_v) ∧ (x0_v < (MakotoPkg.m_math.sf_power (10 : Int) x0_n))) →
  (h2 : MakotoPkg.m_math.sf_span x0_data x0_at x0_n (10 : Int) (0 : Int) x0_v) →
  (MakotoPkg.m_math.sf_read x0_data x0_at x0_n) = x0_v'
first='∀ (x0_a : List Int) (x0_b : List Int) (x0_at : Int) (x0_n : Int) (x0_rad : Int) (x0_tag : Int) (x0_v : Int),
  (h1 : MakotoPkg.m_math.sf_span x0_a x0_at x0_n x0_rad x0_tag x0_v) →
  (h2 : (Makoto.Seq.get x0_b (x0_at + x0_n)) = (x0_tag + ((x0_v / (MakotoPkg.m_math.sf_power x0_rad x0_n)) % x0_rad))) →
  '
extension='(h3 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_b)) → (((0 : Int) ≤ (Makoto.Seq.get x0_b w0)) ∧ ((Makoto.Seq.get x0_b w0) ≤ (255 : Int))))) →
  (h4 : ((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_n)) ∧ ((x0_at + x0_n) < (Makoto.Seq.len x0_a))) ∧ ((Makoto.Seq.len x0_a) = (Makoto.Seq.len x0_b))) →
  (h5 : ∀ b3_i : Int, ((x0_at ≤ b3_i) ∧ (b3_i < (x0_at + x0_n))) → ((Makoto.Seq.get x0_a b3_i) = (Makoto.Seq.get x0_b b3_i))) →
  MakotoPkg.m_math.sf_span x0_b x0_at (x0_n + (1 : Int)) x0_rad x0_tag x0_v'
index='(h3 : ((x0_v / x0_rad) / (MakotoPkg.m_math.sf_power x0_rad (x0_n - (1 : Int)))) = (x0_v / (MakotoPkg.m_math.sf_power x0_rad x0_n))) →
  (Makoto.Seq.get x0_b ((x0_at + (1 : Int)) + (x0_n - (1 : Int)))) = (x0_tag + (((x0_v / x0_rad) / (MakotoPkg.m_math.sf_power x0_rad (x0_n - (1 : Int)))) % x0_rad))'
claim 0 decimal "$decode"
claim 0 extend "$first$extension"
claim 0 reindex "$first$index"
claim 3 no-bound "$(printf '%s' "$decode" | sed '/(h1 :/d')"
claim 3 inclusive "$(printf '%s' "$decode" | sed 's/x0_v </x0_v ≤/')"
claim 3 signed "$(printf '%s' "$decode" | sed 's/(0 : Int) ≤/(-1 : Int) ≤/')"
claim 3 marked "$(printf '%s' "$decode" | sed 's/(0 : Int) x0_v/(1 : Int) x0_v/')"
claim 3 conditional "$(printf '%s' "$decode" | sed 's/h2 : /h2 : (false = true) → /')"
claim 3 missing-prefix "$(printf '%s' "$first$extension" | sed '/(h5 :/d')"
claim 3 short-prefix "$(printf '%s' "$first$extension" | sed 's/b3_i < (x0_at + x0_n)/b3_i < x0_at/')"
claim 3 overrun "$(printf '%s' "$first$extension" | sed 's/x0_n) < (Makoto/x0_n) ≤ (Makoto/')"
claim 3 missing-domain "$(printf '%s' "$first$extension" | sed '/(h3 :/d')"
claim 3 changed-domain "$(printf '%s' "$first$extension" | sed 's/(255 : Int)/(256 : Int)/')"
claim 3 missing-read "$(printf '%s' "$first$extension" | sed '/(h2 :/d')"
claim 3 changed-marker "$(printf '%s' "$first$extension" | sed 's/x0_tag +/x0_rad +/')"
claim 3 missing-carry "$(printf '%s' "$first$index" | sed '/(h3 :/d')"
claim 3 changed-index "$(printf '%s' "$first$index" | sed 's/x0_at + (1/x0_at + (2/')"
defs=$(printf '%s' "$base" | sed 's/(10 : Int)/(11 : Int)/')
defs="$defs
"
claim 3 wrong-radix "$decode"
defs=$(printf '%s' "$base" | sed 's/then (1 : Int) else/then (2 : Int) else/')
defs="$defs
"
claim 3 bad-power "$decode"
claim 3 bad-power-extension "$first$extension"
defs=$(printf '%s' "$base" | sed 's/else False/else True/')
defs="$defs
"
claim 3 bad-digits "$decode"
claim 3 bad-digits-extension "$first$extension"
defs=$(printf '%s' "$base" | sed 's/(x0_width - (1 : Int))/(x0_width - (2 : Int))/')
defs="$defs
"
claim 3 bad-step "$decode"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Positional decoding controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = f4dccb40069b15083774d919ea8ce021c811543b437969b75cbbb881c8c387ef ]
    grep -q '^total 2804 .* open 314$' "$tmp/out"
    echo 'Matched the ordered list of 314 open Norito statements.'
fi
