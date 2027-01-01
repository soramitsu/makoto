#!/bin/sh
# Check valid pairs, impossible transfers and both sides of a scan join.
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
    "$derive" archive-coverage-v64 "$1" "$2" >"$tmp/out" || code=$?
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
    elif [ "$2" = joined ]; then
        grep -q '^total 1 .* leading 1 open 0$' "$tmp/out"
    else
        # Shorter instances may also close using earlier arithmetic rules.
        grep -q '^total 1 .* open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

def m_bytes.sf_bulk (x0_s : List Int) (x0_p : Int) (x0_r : Int) (x0_c : Int) : Prop :=
  x0_c = (0 : Int)

def m_bytes.sf_follow (x0_a : Int) (x0_b : Int) : Prop :=
  (((¬((x0_a = (224 : Int)) ∧ (x0_b < (160 : Int)))) ∧ (¬((x0_a = (237 : Int)) ∧ (x0_b ≥ (160 : Int))))) ∧ (¬((x0_a = (240 : Int)) ∧ (x0_b < (144 : Int))))) ∧ (¬((x0_a = (244 : Int)) ∧ (x0_b ≥ (144 : Int))))

def m_bytes.sf_need (x0_lead : Int) : Int :=
  if x0_lead < (224 : Int) then (1 : Int) else (if x0_lead < (240 : Int) then (2 : Int) else (3 : Int))

def m_bytes.sf_step (x0_buf : List Int) (x0_i : Int) (x0_cap : Int) : Prop :=
  @dite Prop ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_buf)) → (((0 : Int) ≤ (Makoto.Seq.get x0_buf w0)) ∧ ((Makoto.Seq.get x0_buf w0) ≤ (255 : Int))))) ∧ (((0 : Int) ≤ x0_i) ∧ ((x0_i ≤ x0_cap) ∧ (x0_cap ≤ (Makoto.Seq.len x0_buf))))) (Classical.propDecidable _) (fun g0 => if c1 : x0_i = x0_cap then True else (let b4_lead : Int := Makoto.Seq.get x0_buf x0_i; if c2 : b4_lead < (128 : Int) then (MakotoPkg.m_bytes.sf_step x0_buf (x0_i + (1 : Int)) x0_cap) else (if c3 : (x0_cap - x0_i) ≥ (16 : Int) then (MakotoPkg.m_bytes.sf_bulk x0_buf x0_i x0_cap (0 : Int)) else (@dite Prop (if c5 : b4_lead < (194 : Int) then True else (b4_lead > (244 : Int))) (Classical.propDecidable _) (fun c4 => False) (fun c4 => if c6 : (MakotoPkg.m_bytes.sf_need (Makoto.Seq.get x0_buf x0_i)) ≤ (0 : Int) then False else (let b5_stop : Int := (x0_i + (1 : Int)) + (MakotoPkg.m_bytes.sf_need b4_lead); @dite Prop (@dite Prop (if c9 : b5_stop ≤ x0_cap then (MakotoPkg.m_bytes.sf_follow b4_lead (Makoto.Seq.get x0_buf (x0_i + (1 : Int)))) else False) (Classical.propDecidable _) (fun c8 => let m0 : Int := x0_i + (1 : Int); let m1 : Int := b5_stop; ∀ b6_i : Int, if c10 : (m0 ≤ b6_i) ∧ (b6_i < m1) then (let b7_chain : Int := (128 : Int); let b8_chain : Int := Makoto.Seq.get x0_buf b6_i; let b9_chain : Int := (191 : Int); if c11 : b7_chain ≤ b8_chain then (b8_chain ≤ b9_chain) else False) else True) (fun c8 => False)) (Classical.propDecidable _) (fun c7 => MakotoPkg.m_bytes.sf_step x0_buf b5_stop x0_cap) (fun c7 => False))))))) (fun g0 => False)
termination_by ((x0_cap - x0_i) + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_bytes.sf_ok (x0_buf : List Int) (x0_i : Int) (x0_cap : Int) : Prop :=
  (((0 : Int) ≤ x0_i) ∧ ((x0_i ≤ x0_cap) ∧ (x0_cap ≤ (Makoto.Seq.len x0_buf)))) ∧ (MakotoPkg.m_bytes.sf_step x0_buf x0_i x0_cap)

def m_bytes.sf_two (x0_first : Int) (x0_second : Int) : Prop :=
  ((x0_first < (128 : Int)) ∧ (x0_second < (128 : Int))) ∨ ((((194 : Int) ≤ x0_first) ∧ (x0_first ≤ (223 : Int))) ∧ (((128 : Int) ≤ x0_second) ∧ (x0_second ≤ (191 : Int))))

end MakotoPkg
'
defs=$base
vars='∀ (x0_s : List Int) (x0_a : Int) (x0_n : Int) (x0_p : Int) (x0_v : Int) (x0_j : Int) (x0_lim : Int) (x0_next : Int) (x0_i : Int) (x0_flag : Bool),'
bytes='(h1 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_s)) → (((0 : Int) ≤ (Makoto.Seq.get x0_s w0)) ∧ ((Makoto.Seq.get x0_s w0) ≤ (255 : Int))))) →'
first='(MakotoPkg.m_bytes.sf_step x0_s x0_a x0_n)'
prior="$first ↔ ((∀ b3_j : Int, ((x0_p ≤ b3_j) ∧ (b3_j < x0_lim)) → (((128 : Int) ≤ (Makoto.Seq.get x0_s b3_j)) ∧ ((Makoto.Seq.get x0_s b3_j) ≤ (191 : Int)))) ∧ (MakotoPkg.m_bytes.sf_step x0_s x0_lim x0_n))"
pair='(MakotoPkg.m_bytes.sf_two (Makoto.Seq.get x0_s x0_a) (Makoto.Seq.get x0_s (x0_a + (1 : Int))))'
bounds='(x0_n = (x0_a + (2 : Int))) → (((((194 : Int) ≤ (Makoto.Seq.get x0_s x0_a)) ∧ ((Makoto.Seq.get x0_s x0_a) ≤ (223 : Int))) ∧ (x0_lim = x0_n)) ∧ ((x0_p = x0_lim) → (((128 : Int) ≤ (Makoto.Seq.get x0_s (x0_a + (1 : Int)))) ∧ ((Makoto.Seq.get x0_s (x0_a + (1 : Int))) ≤ (191 : Int)))))'
advance="$vars
  (h1 : $prior) →
  (h2 : $bounds) →
  (h3 : x0_p = (x0_a + (1 : Int))) →
  (h4 : x0_j = x0_p) →
  (h5 : x0_v = (Makoto.Seq.get x0_s x0_j)) →"
ok="$advance
  (h6 : x0_v = (171 : Int)) →
  $(printf '%s' "$bounds" | sed 's/x0_p/x0_next/')"
claim 0 valid_second "$ok"
claim 3 bad_second "$(printf '%s' "$ok" | sed '/(h6 :/s/171/192/')"
claim 3 gap "$(printf '%s' "$ok" | sed '/(h3 :/d')"
claim 3 wrong_first "$(printf '%s' "$ok" | sed '/(h2 :/s/194/193/')"
bad="$advance
  (h6 : x0_v = (192 : Int)) →
  (((x0_a < x0_n) ∧ (x0_n ≤ (Makoto.Seq.len x0_s))) ∧ (x0_n = (x0_a + (2 : Int)))) → ((false = true) ↔ $pair)"
claim 0 invalid_second "$bad"
claim 3 allowed "$(printf '%s' "$bad" | sed '/(h6 :/s/192/191/')"
claim 3 different_read "$(printf '%s' "$bad" | sed '/(h4 :/s/x0_p/x0_i/')"
short='((Makoto.Seq.get x0_s x0_a) < (128 : Int)) ∨ (x0_n < (x0_a + (16 : Int)))'
reached="$vars
  (h1 : (x0_i > x0_a) → ($short)) →
  (h2 : x0_i = (x0_a + (1 : Int))) →"
claim 0 short_input "$reached
  $short"
skip="$reached
  ((((x0_a < x0_n) ∧ (x0_n ≤ (Makoto.Seq.len x0_s))) ∧ ((x0_a + (16 : Int)) ≤ x0_n)) ∧ ((Makoto.Seq.get x0_s x0_a) ≥ (128 : Int))) → ((false = true) ↔ (MakotoPkg.m_bytes.sf_bulk x0_s x0_a x0_n (0 : Int)))"
claim 0 excluded_block "$skip"
claim 3 bad_progress "$(printf '%s' "$skip" | sed '/(h2 :/s/1 : Int/0 : Int/')"
claim 3 changed_threshold "$(printf '%s' "$skip" | sed '/(h1 :/s/16 : Int/17 : Int/')"
merged="$vars
  $bytes
  (h2 : $first ↔ (MakotoPkg.m_bytes.sf_step x0_s x0_i x0_n)) →
  (h3 : (x0_i = (x0_a + (1 : Int))) → ((Makoto.Seq.get x0_s x0_a) < (128 : Int))) →
  (h4 : ((0 : Int) ≤ x0_i) ∧ ((x0_i < x0_n) ∧ (x0_n ≤ (Makoto.Seq.len x0_s)))) →
  (h5 : x0_j = x0_i) →
  (h6 : x0_v = (Makoto.Seq.get x0_s x0_j)) →
  (h7 : (x0_flag = true) → ($prior)) →
  (h8 : (x0_flag = true) → ($bounds)) →
  (h9 : (x0_flag = true) → (x0_p = x0_lim)) →
  (h10 : (x0_flag = true) → (x0_next = x0_lim)) →
  (h11 : (x0_flag = false) → (x0_next = (x0_i + (1 : Int)))) →
  (h12 : (x0_flag = false) → (x0_v < (128 : Int))) →"
joined="$merged
  $first ↔ (MakotoPkg.m_bytes.sf_step x0_s x0_next x0_n)"
claim 0 joined "$joined"
claim 3 changed_ascii "$(printf '%s' "$joined" | sed '/(h12 :/s/128/129/')"
claim 3 not_empty "$(printf '%s' "$joined" | sed '/(h9 :/d')"
claim 3 wrong_position "$(printf '%s' "$joined" | sed '/(h10 :/s/x0_lim/x0_n/')"
both="$merged
  ((x0_n = (x0_a + (2 : Int))) ∧ (x0_next = x0_n)) → $pair"
claim 0 both "$both"
claim 3 missing_first "$(printf '%s' "$both" | sed '/(h3 :/d')"
claim 3 missing_second "$(printf '%s' "$both" | sed '/(h12 :/d')"
claim 3 changed_guard "$(printf '%s' "$both" | sed '/(h8 :/s/true/false/')"
defs=$(printf '%s' "$base" | sed 's/x0_second ≤ (191 : Int)/x0_second ≤ (192 : Int)/')
defs="$defs
"
claim 3 changed_pair "$bad"
defs=$(printf '%s' "$base" | sed 's/b4_lead < (128 : Int)/b4_lead < (127 : Int)/')
defs="$defs
"
claim 3 changed_scan "$joined"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Two-byte scan controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = d355dee8086e762434567679d6c15407be820674d19d990c56890210b9ec95a5 ]
    grep -q '^total 2804 .* leading 6 open 223$' "$tmp/out"
    echo 'Matched the ordered list of 223 open Norito statements.'
fi
