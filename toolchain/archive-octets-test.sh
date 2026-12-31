#!/bin/sh
# Check the guarded eight-byte model, digit invariant and read loop.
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
    "$derive" archive-coverage-v73 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* octets 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

def m_codec.sf_read (x0_data : List Int) (x0_at : Int) (x0_count : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ (((0 : Int) ≤ x0_count) ∧ (x0_count ≤ (8 : Int)))) ∧ ((x0_at + x0_count) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_count = (0 : Int) then (0 : Int) else (let b3_last : Int := x0_count - (1 : Int); Makoto.bor (64 : Nat) false (MakotoPkg.m_codec.sf_read x0_data x0_at b3_last) (((Makoto.Seq.get x0_data (x0_at + b3_last)) * (Makoto.pow2 (b3_last * (8 : Int)))) % (18446744073709551616 : Int)))) (fun g0 => (0 : Int))
termination_by (x0_count + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
defs=$base
vars='∀ (x0_data : List Int) (x0_off : Int) (x0_n : Int) (x0_value : Int) (x0_acc : Int) (x0_next : Int) (x0_idx : Int) (x0_byte : Int) (x0_scale : Int) (x0_hi : Int),'
domain="$vars
  (h1 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) →
  (h2 : (0 : Int) ≤ x0_off) →"
word='MakotoPkg.m_codec.sf_read'
written="$domain
  (h3 : (x0_off + (8 : Int)) ≤ (Makoto.Seq.len x0_data)) →
  (h4 : ((0 : Int) ≤ x0_value) ∧ (x0_value ≤ (18446744073709551615 : Int))) →
  (h5 : x0_n = (8 : Int)) →
  (h6 : ∀ b2_j : Int, (((0 : Int) ≤ b2_j) ∧ (b2_j < x0_n)) → ((Makoto.Seq.get x0_data (x0_off + b2_j)) = ((x0_value / (Makoto.pow2 (b2_j * (8 : Int)))) % (256 : Int)))) →
  ($word x0_data x0_off (8 : Int)) = x0_value"
claim 0 written "$written"
claim 3 wrong_shift "$(printf '%s' "$written" | sed '/(h6 :/s/8 : Int/7 : Int/')"
claim 3 wrong_base "$(printf '%s' "$written" | sed '/(h6 :/s/256/255/')"
claim 3 missing_byte "$(printf '%s' "$written" | sed '/(h5 :/s/8 : Int/7 : Int/')"
claim 3 out_of_range "$(printf '%s' "$written" | sed '/(h4 :/s/18446744073709551615/18446744073709551616/')"
claim 3 negative "$(printf '%s' "$written" | sed '/(h4 :/s/(0 : Int)/(1 : Int)/; /(h4 :/s/≤ x0_value/≥ x0_value/')"
claim 3 wrong_offset "$(printf '%s' "$written" | sed '/(h6 :/s/x0_off +/x0_idx +/')"
claim 3 guarded_digits "$(printf '%s' "$written" | sed '/(h6 :/s/(0 : Int) ≤ b2_j/(1 : Int) ≤ b2_j/')"
claim 3 missing_domain "$(printf '%s' "$written" | sed '/(h1 :/d')"
claim 3 short_buffer "$(printf '%s' "$written" | sed '/(h3 :/s/8 : Int/7 : Int/')"
read="$domain
  (h3 : ((0 : Int) ≤ x0_n) ∧ (x0_n < (8 : Int))) →
  (h4 : (x0_off + x0_n) < (Makoto.Seq.len x0_data)) →
  (h5 : x0_acc = ($word x0_data x0_off x0_n)) →
  (h6 : x0_idx = (x0_off + x0_n)) →
  (h7 : x0_byte = (Makoto.Seq.get x0_data x0_idx)) →
  (h8 : x0_scale = (x0_n * (8 : Int))) →
  (h9 : x0_hi = ((x0_byte * (Makoto.pow2 x0_scale)) % (18446744073709551616 : Int))) →
  (h10 : x0_value = (Makoto.bor (64 : Nat) false x0_acc x0_hi)) →
  (h11 : x0_next = (x0_n + (1 : Int))) →
  x0_value = ($word x0_data x0_off x0_next)"
claim 0 read "$read"
claim 3 signed "$(printf '%s' "$read" | sed '/(h10 :/s/false/true/')"
claim 3 width "$(printf '%s' "$read" | sed '/(h10 :/s/64/32/')"
claim 3 wrong_combine "$(printf '%s' "$read" | sed '/(h10 :/s/bor/band/')"
claim 3 increment "$(printf '%s' "$read" | sed '/(h11 :/s/1 : Int/2 : Int/')"
claim 3 alias "$(printf '%s' "$read" | sed '/(h7 :/s/x0_idx/x0_off/')"
claim 3 shift "$(printf '%s' "$read" | sed '/(h8 :/s/8 : Int/7 : Int/')"
claim 3 missing_base "$(printf '%s' "$read" | sed '/(h5 :/d')"
claim 3 past_end "$(printf '%s' "$read" | sed '/(h4 :/s/</≤/')"
claim 3 high_count "$(printf '%s' "$read" | sed '/(h3 :/s/</≤/')"
claim 3 hidden_index "$(printf '%s' "$read" | sed '/(h6 :/s/x0_idx = (x0_off + x0_n)/(x0_n = (0 : Int)) → (x0_idx = (x0_off + x0_n))/')"
defs=$(printf '%s' "$base" | sed 's/18446744073709551616/4294967296/')
defs="$defs
"
[ "$defs" != "$base" ]
claim 3 changed_word "$written"
claim 3 changed_step "$read"
defs=$base
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Little-endian round trip controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 95aa45caf1dc8ddfcdf4e0c899cbc1532bfb3b6253580ea8c0a5cfd7181c0afc ]
    grep -q '^total 2804 .* octets 2 open 192$' "$tmp/out"
    echo 'Matched the ordered list of 192 open Norito statements.'
fi
