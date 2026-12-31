#!/bin/sh
# Check ground declarations with alternate inputs, domains and call arguments.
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
    "$derive" archive-coverage-v33 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* evaluated 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

structure m_sample.T_Packet where
  f_bytes : List Int
  f_count : Int
deriving DecidableEq

def m_sample.sf_fill (x0_data : List Int) (x0_n : Int) : List Int :=
  @dite (List Int) ((((Makoto.Seq.len x0_data) = (3 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (3 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (3 : Int)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then (List.replicate (3 : Nat) (0 : Int)) else (let b0_prev : List Int := MakotoPkg.m_sample.sf_fill x0_data (x0_n - (1 : Int)); let b1_i : Int := x0_n - (1 : Int); Makoto.Seq.update b0_prev b1_i (Makoto.bxor (8 : Nat) false (Makoto.Seq.get x0_data b1_i) (x0_n * (7 : Int))))) (fun g0 => ([] : List Int))
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_sample.sf_box (x0_n : Int) : MakotoPkg.m_sample.T_Packet :=
  ({ f_bytes := (MakotoPkg.m_sample.sf_fill ([(1 : Int), (2 : Int), (4 : Int)] : List Int) x0_n), f_count := (x0_n % (18446744073709551616 : Int)) } : MakotoPkg.m_sample.T_Packet)

def m_sample.sf_pair (x0_x : Int) (x0_y : Int) : List Int :=
  ([(Makoto.Seq.get (MakotoPkg.m_sample.sf_box x0_x).f_bytes (2 : Int)), (Makoto.Seq.get (MakotoPkg.m_sample.sf_box x0_y).f_bytes (2 : Int))] : List Int)

end MakotoPkg
'
defs=$base
direct='([(6 : Int), (12 : Int), (17 : Int)] : List Int) = (MakotoPkg.m_sample.sf_fill ([(1 : Int), (2 : Int), (4 : Int)] : List Int) (3 : Int))'
record='({ f_bytes := ([(6 : Int), (12 : Int), (17 : Int)] : List Int), f_count := (3 : Int) } : MakotoPkg.m_sample.T_Packet) = (MakotoPkg.m_sample.sf_box (3 : Int))'
cache='([(0 : Int), (17 : Int)] : List Int) = (MakotoPkg.m_sample.sf_pair (2 : Int) (3 : Int))'
alias='∀ (x0_input : List Int) (x0_values : List Int) (t0_0 : List Int),
  (h1 : x0_input = ([(1 : Int), (2 : Int), (4 : Int)] : List Int)) →
  (h2 : t0_0 = (MakotoPkg.m_sample.sf_fill x0_input (2 : Int))) →
  (h3 : x0_values = t0_0) →
  x0_values = ([(6 : Int), (12 : Int), (0 : Int)] : List Int)'
claim 0 recurrence "$direct"
claim 0 record "$record"
claim 0 cache "$cache"
claim 0 contextual "$alias"
claim 0 different "¬($(printf '%s' "$direct" | sed 's/(17 : Int)/(18 : Int)/'))"
claim 3 opposite "¬($direct)"
claim 3 changed-input "$(printf '%s' "$direct" | sed 's/(4 : Int)/(5 : Int)/')"
claim 3 changed-output "$(printf '%s' "$direct" | sed 's/(17 : Int)/(18 : Int)/')"
claim 3 cached-as-other "$(printf '%s' "$cache" | sed 's/(17 : Int)/(0 : Int)/')"
claim 3 conditional "$(printf '%s' "$alias" | sed 's/h2 : /h2 : False → /')"
claim 3 cycle "$(printf '%s' "$alias" | sed 's/x0_values = t0_0/x0_values = x0_values/')"
claim 3 reordered "$(printf '%s' "$record" | sed 's/f_bytes/f_count/;s/f_count := (3/f_bytes := (3/')"
defs=$(printf '%s\n' "$base" | sed 's/(255 : Int)/(3 : Int)/')
defs="$defs
"
claim 3 out-of-domain "$direct"
defs=$(printf '%s\n' "$base" | sed 's/Seq.get x0_data b1_i/Seq.get x0_data (3 : Int)/')
defs="$defs
"
claim 3 read-outside "$direct"
defs=$(printf '%s\n' "$base" | sed 's/Seq.update b0_prev b1_i/Seq.update b0_prev (3 : Int)/')
defs="$defs
"
claim 3 write-outside "$direct"
defs=$(printf '%s\n' "$base" | sed 's/sf_fill x0_data (x0_n - (1 : Int))/sf_fill x0_data x0_n/')
defs="$defs
"
claim 3 nondecreasing "$direct"
defs=$(printf '%s\n' "$base" | sed 's/makoto_decreasing/unrecognized/')
defs="$defs
"
claim 3 malformed-measure "$direct"
defs=$(printf '%s\n' "$base" | sed 's/(x0_n \* (7 : Int))/(x0_n * (18446744073709551615 : Int))/')
defs="$defs
"
claim 3 arithmetic-limit "$direct"
defs=$(printf '%s\n' "$base" | sed 's/Makoto.bxor/Makoto.unsupported/')
defs="$defs
"
claim 3 unsupported "$direct"
defs=$(printf '%s\n%s\n' "$base" "$base")
defs="$defs
"
claim 3 duplicate "$direct"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Ground evaluation controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 7e70fe30bbcb28f2ef68037e09bea76dd8b7f0b758818b479a9baa8ecc8b9b2e ]
    grep -q '^total 2804 .* open 369$' "$tmp/out"
    echo 'Matched the ordered list of 369 open Norito statements.'
fi
