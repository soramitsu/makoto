#!/bin/sh
# Check seven-bit groups, continuation markers and disjoint assembly.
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
    "$derive" archive-coverage-v57 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* seven 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

def m_sample.sf_limit (x0_radix : Int) (x0_n : Int) : Int :=
  if g0 : (x0_radix > (0 : Int)) ∧ (x0_n ≥ (0 : Int)) then (if c1 : x0_n = (0 : Int) then (1 : Int) else (x0_radix * (MakotoPkg.m_sample.sf_limit x0_radix (x0_n - (1 : Int))))) else (0 : Int)
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_sample.sf_cells (x0_data : List Int) (x0_at : Int) (x0_n : Int) (x0_radix : Int) (x0_marker : Int) (x0_value : Int) : Prop :=
  @dite Prop ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((x0_radix > (0 : Int)) ∧ (x0_n ≥ (0 : Int))) ∧ ((0 : Int) ≤ x0_at)) ∧ ((x0_at + x0_n) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then True else (if c2 : (Makoto.Seq.get x0_data x0_at) = (x0_marker + (x0_value % x0_radix)) then (MakotoPkg.m_sample.sf_cells x0_data (x0_at + (1 : Int)) (x0_n - (1 : Int)) x0_radix x0_marker (x0_value / x0_radix)) else False)) (fun g0 => False)
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_sample.sf_count (x0_value : Int) : Int :=
  if g0 : x0_value ≥ (0 : Int) then (if c1 : x0_value < (128 : Int) then (1 : Int) else ((1 : Int) + (MakotoPkg.m_sample.sf_count (x0_value / (128 : Int))))) else (0 : Int)
termination_by (x0_value + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
defs=$base
count='MakotoPkg.m_sample.sf_count'
limit='MakotoPkg.m_sample.sf_limit (128 : Int)'
cells='MakotoPkg.m_sample.sf_cells x0_data x0_at'
progress="∀ (x0_at : Int) (x0_n : Int) (x0_pos : Int) (x0_next : Int) (x0_rest : Int),
  (h1 : x0_at ≤ x0_pos) →
  (h2 : (x0_pos + ($count x0_rest)) = (x0_at + x0_n)) →
  (h3 : ((128 : Int) ≤ x0_rest) ∧ (x0_rest ≤ (18446744073709551615 : Int))) →
  (h4 : x0_next = (x0_pos + (1 : Int))) →
  (x0_at ≤ x0_next) ∧ (x0_next < (x0_at + x0_n))"
claim 0 progress "$progress"
claim 3 last_group "$(printf '%s' "$progress" | sed '/(h3 :/s/128 : Int/127 : Int/')"
claim 3 extra_step "$(printf '%s' "$progress" | sed '/(h4 :/s/1 : Int/2 : Int/')"
claim 3 different_end "$(printf '%s' "$progress" | sed '/(h2 :/s/x0_n/x0_next/')"
stored='∀ (x0_data : List Int) (x0_out : List Int) (x0_i : Int) (x0_offset : Int) (x0_n : Int) (x0_v : Int) (x0_a : Int) (x0_b : Int) (x0_byte : Int),
  (h1 : ((0 : Int) ≤ x0_i) ∧ (x0_i < (Makoto.Seq.len x0_data))) →
  (h2 : x0_v = (x0_n / (4 : Int))) →
  (h3 : x0_a = (Makoto.band (64 : Nat) false x0_v (127 : Int))) →
  (h4 : x0_b = x0_a) →
  (h5 : x0_byte = (Makoto.bor (8 : Nat) false x0_b (128 : Int))) →
  (h6 : x0_out = (Makoto.Seq.update x0_data x0_i x0_byte)) →
  (Makoto.Seq.get x0_out (x0_offset + (x0_i - x0_offset))) = ((128 : Int) + ((x0_n / (4 : Int)) % (128 : Int)))'
claim 0 stored "$stored"
claim 3 no_bounds "$(printf '%s' "$stored" | sed '/(h1 :/d')"
claim 3 bad_mask "$(printf '%s' "$stored" | sed '/(h3 :/s/127 : Int/126 : Int/')"
claim 3 bad_marker "$(printf '%s' "$stored" | sed '/(h5 :/s/128 : Int/64 : Int/')"
claim 3 signed_flag "$(printf '%s' "$stored" | sed '/(h5 :/s/false/true/')"
claim 3 wrong_index "$(printf '%s' "$stored" | sed '/(h6 :/s/x0_i/x0_offset/')"
claim 3 stale_alias "$(printf '%s' "$stored" | sed '/(h4 :/s/x0_a/x0_v/')"
read="∀ (x0_data : List Int) (x0_other : List Int) (x0_at : Int) (x0_pos : Int) (x0_next : Int) (x0_shift : Int) (x0_old : Int) (x0_byte : Int) (x0_group : Int) (x0_high : Int) (x0_full : Int),
  (h1 : (x0_at ≤ x0_pos) ∧ (x0_pos < (Makoto.Seq.len x0_data))) →
  (h2 : x0_shift = ((x0_pos - x0_at) * (7 : Int))) →
  (h3 : x0_shift ≤ (56 : Int)) →
  (h4 : $cells (x0_pos - x0_at) (128 : Int) (128 : Int) x0_old) →
  (h5 : (0 : Int) ≤ x0_old) →
  (h6 : x0_old < ($limit (x0_pos - x0_at))) →
  (h7 : x0_byte = (Makoto.Seq.get x0_data x0_pos)) →
  (h8 : ((128 : Int) ≤ x0_byte) ∧ (x0_byte ≤ (255 : Int))) →
  (h9 : x0_group = (Makoto.band (8 : Nat) false x0_byte (127 : Int))) →
  (h10 : x0_high = (x0_group * (Makoto.pow2 x0_shift))) →
  (h11 : x0_full = (Makoto.bor (64 : Nat) false x0_old x0_high)) →
  (h12 : x0_next = (x0_pos + (1 : Int))) →"
assembled="$read
  $cells (x0_next - x0_at) (128 : Int) (128 : Int) x0_full"
fits="$read
  x0_full < ($limit (x0_next - x0_at))"
claim 0 assembled "$assembled"
claim 0 fits "$fits"
claim 3 bad_shift "$(printf '%s' "$assembled" | sed '/(h2 :/s/7 : Int/6 : Int/')"
claim 3 truncation "$(printf '%s' "$assembled" | sed '/(h3 :/s/56 : Int/63 : Int/')"
claim 3 no_prefix "$(printf '%s' "$assembled" | sed '/(h4 :/d')"
claim 3 signed_input "$(printf '%s' "$fits" | sed '/(h5 :/d')"
claim 3 overlap "$(printf '%s' "$fits" | sed '/(h6 :/d')"
claim 3 wrong_source "$(printf '%s' "$assembled" | sed '/(h7 :/s/x0_data/x0_other/')"
claim 3 unmarked "$(printf '%s' "$assembled" | sed '/(h8 :/s/128 : Int/0 : Int/')"
claim 3 dropped_bit "$(printf '%s' "$assembled" | sed '/(h9 :/s/127 : Int/126 : Int/')"
claim 3 wrong_sign "$(printf '%s' "$fits" | sed '/(h11 :/s/false/true/')"
claim 3 stale_length "$(printf '%s' "$fits" | sed '/(h12 :/s/1 : Int/0 : Int/')"
defs=$(printf '%s' "$base" | sed 's/then (1 : Int) else ((1 : Int) +/then (1 : Int) else ((0 : Int) +/')
defs="$defs
"
claim 3 changed_count "$progress"
defs=$(printf '%s' "$base" | sed 's/x0_marker + /x0_marker - /')
defs="$defs
"
claim 3 changed_digits "$assembled"
defs=$(printf '%s' "$base" | sed 's/x0_radix \* /x0_radix + /')
defs="$defs
"
claim 3 changed_power "$fits"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Seven-bit group controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = f9f9eaffca4e1115627b61708d86f9055f3e2133fa5d3760fd8e2eb2e8072cf5 ]
    grep -q '^total 2804 .* open 251$' "$tmp/out"
    echo 'Matched the ordered list of 251 open Norito statements.'
fi
