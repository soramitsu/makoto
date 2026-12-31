#!/bin/sh
# Check recursive scan domains and rejection boundary cases.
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
    "$derive" archive-coverage-v62 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* walking 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

def m_bytes.sf_bulk (x0_s : List Int) (x0_p : Int) (x0_r : Int) (x0_c : Int) : Prop :=
  x0_c = (0 : Int)

def m_bytes.sf_follow (x0_a : Int) (x0_b : Int) : Prop :=
  x0_a = x0_b

def m_bytes.sf_need (x0_lead : Int) : Int :=
  if x0_lead < (224 : Int) then (1 : Int) else (if x0_lead < (240 : Int) then (2 : Int) else (3 : Int))

def m_bytes.sf_step (x0_buf : List Int) (x0_i : Int) (x0_cap : Int) : Prop :=
  @dite Prop ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_buf)) → (((0 : Int) ≤ (Makoto.Seq.get x0_buf w0)) ∧ ((Makoto.Seq.get x0_buf w0) ≤ (255 : Int))))) ∧ (((0 : Int) ≤ x0_i) ∧ ((x0_i ≤ x0_cap) ∧ (x0_cap ≤ (Makoto.Seq.len x0_buf))))) (Classical.propDecidable _) (fun g0 => if c1 : x0_i = x0_cap then True else (let b4_lead : Int := Makoto.Seq.get x0_buf x0_i; if c2 : b4_lead < (128 : Int) then (MakotoPkg.m_bytes.sf_step x0_buf (x0_i + (1 : Int)) x0_cap) else (if c3 : (x0_cap - x0_i) ≥ (16 : Int) then (MakotoPkg.m_bytes.sf_bulk x0_buf x0_i x0_cap (0 : Int)) else (@dite Prop (if c5 : b4_lead < (194 : Int) then True else (b4_lead > (244 : Int))) (Classical.propDecidable _) (fun c4 => False) (fun c4 => if c6 : (MakotoPkg.m_bytes.sf_need (Makoto.Seq.get x0_buf x0_i)) ≤ (0 : Int) then False else (let b5_stop : Int := (x0_i + (1 : Int)) + (MakotoPkg.m_bytes.sf_need b4_lead); @dite Prop (@dite Prop (if c9 : b5_stop ≤ x0_cap then (MakotoPkg.m_bytes.sf_follow b4_lead (Makoto.Seq.get x0_buf (x0_i + (1 : Int)))) else False) (Classical.propDecidable _) (fun c8 => let m0 : Int := x0_i + (1 : Int); let m1 : Int := b5_stop; ∀ b6_i : Int, if c10 : (m0 ≤ b6_i) ∧ (b6_i < m1) then (let b7_chain : Int := (128 : Int); let b8_chain : Int := Makoto.Seq.get x0_buf b6_i; let b9_chain : Int := (191 : Int); if c11 : b7_chain ≤ b8_chain then (b8_chain ≤ b9_chain) else False) else True) (fun c8 => False)) (Classical.propDecidable _) (fun c7 => MakotoPkg.m_bytes.sf_step x0_buf b5_stop x0_cap) (fun c7 => False))))))) (fun g0 => False)
termination_by ((x0_cap - x0_i) + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_bytes.sf_ok (x0_buf : List Int) (x0_i : Int) (x0_cap : Int) : Prop :=
  (((0 : Int) ≤ x0_i) ∧ ((x0_i ≤ x0_cap) ∧ (x0_cap ≤ (Makoto.Seq.len x0_buf)))) ∧ (MakotoPkg.m_bytes.sf_step x0_buf x0_i x0_cap)

end MakotoPkg
'
defs=$base
vars='∀ (x0_s : List Int) (x0_a : Int) (x0_n : Int) (x0_p : Int) (x0_v : Int) (x0_j : Int) (x0_bulk : Int) (cr7 : Bool) (t1_0 : Bool),'
bytes='(h1 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_s)) → (((0 : Int) ≤ (Makoto.Seq.get x0_s w0)) ∧ ((Makoto.Seq.get x0_s w0) ≤ (255 : Int))))) →'
prefix="$vars
  $bytes
  (h2 : (((0 : Int) ≤ x0_a) ∧ (x0_a ≤ x0_p)) ∧ (x0_n ≤ (Makoto.Seq.len x0_s))) →
  (h3 : (MakotoPkg.m_bytes.sf_step x0_s x0_a x0_n) ↔ (MakotoPkg.m_bytes.sf_step x0_s x0_p x0_n)) →"
tail='(MakotoPkg.m_bytes.sf_ok x0_s x0_a x0_n)'
finish="$prefix
  (h4 : x0_p = x0_n) →
  (true = true) ↔ $tail"
claim 0 finished "$finish"
claim 3 no_byte_domain "$(printf '%s' "$finish" | sed '/(h1 :/d')"
claim 3 wrong_position "$(printf '%s' "$finish" | sed '/(h3 :/s/x0_p/x0_a/')"
claim 3 no_stop "$(printf '%s' "$finish" | sed '/(h4 :/d')"
branch="$prefix
  (h4 : x0_p < x0_n) →
  (h5 : x0_j = x0_p) →
  (h6 : x0_v = (Makoto.Seq.get x0_s x0_j)) →"
invalid="$branch
  (h7 : x0_v = (193 : Int)) →
  (h8 : x0_n = (x0_p + (2 : Int))) →
  (false = true) ↔ $tail"
claim 0 invalid "$invalid"
claim 3 plausible_lead "$(printf '%s' "$invalid" | sed '/(h7 :/s/193/194/')"
claim 3 no_read_index "$(printf '%s' "$invalid" | sed '/(h5 :/d')"
claim 3 full_block "$(printf '%s' "$invalid" | sed '/(h8 :/s/2 : Int/16 : Int/')"
claim 3 valid_ascii "$(printf '%s' "$invalid" | sed '/(h7 :/s/193/127/')"
truncated="$branch
  (h7 : x0_v = (240 : Int)) →
  (h8 : x0_n = (x0_p + (3 : Int))) →
  (false = true) ↔ $tail"
claim 0 truncated "$truncated"
claim 3 enough_bytes "$(printf '%s' "$truncated" | sed '/(h8 :/s/3 : Int/4 : Int/')"
claim 3 shorter_sequence "$(printf '%s' "$truncated" | sed '/(h7 :/s/240/239/')"
bulk="$branch
  (h7 : x0_v = (194 : Int)) →
  (h8 : x0_n = (x0_p + (16 : Int))) →
  (h9 : x0_bulk = x0_p) →
  (h10 : ((x0_bulk ≤ x0_n) ∧ (x0_n ≤ (Makoto.Seq.len x0_s))) → ((cr7 = true) ↔ (MakotoPkg.m_bytes.sf_bulk x0_s x0_bulk x0_n (0 : Int)))) →
  (h11 : t1_0 = cr7) →
  (t1_0 = true) ↔ $tail"
claim 0 block "$bulk"
claim 3 missing_correspondence "$(printf '%s' "$bulk" | sed '/(h3 :/d')"
claim 3 missing_delegate "$(printf '%s' "$bulk" | sed '/(h10 :/d')"
claim 3 other_carry "$(printf '%s' "$bulk" | sed '/(h10 :/s/0 : Int/1 : Int/')"
claim 3 wrong_start "$(printf '%s' "$bulk" | sed '/(h9 :/d')"
claim 3 short_block "$(printf '%s' "$bulk" | sed '/(h8 :/s/16 : Int/15 : Int/')"
defs=$(printf '%s' "$base" | sed 's/then True else (let/then False else (let/')
defs="$defs
"
claim 3 changed_base "$finish"
defs=$(printf '%s' "$base" | sed 's/then (2 : Int) else (3 : Int)/then (2 : Int) else (2 : Int)/')
defs="$defs
"
claim 3 changed_length "$truncated"
defs=$(printf '%s' "$base" | sed 's/≥ (16 : Int)/≥ (17 : Int)/')
defs="$defs
"
claim 3 changed_threshold "$bulk"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Recursive scan controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 9c854749a484c201aeea9d803757f9c359be279fdf5f4c5c8795c7218cc8b0db ]
    grep -q '^total 2804 .* open 233$' "$tmp/out"
    echo 'Matched the ordered list of 233 open Norito statements.'
fi
