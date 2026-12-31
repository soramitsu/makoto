#!/bin/sh
# Check the first two bytes and suffix interval of a byte scan.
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
    "$derive" archive-coverage-v63 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* tails 1 open 0$' "$tmp/out"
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

end MakotoPkg
'
defs=$base
vars='∀ (x0_s : List Int) (x0_a : Int) (x0_n : Int) (x0_p : Int) (x0_v : Int) (x0_j : Int) (x0_lim : Int) (x0_next : Int) (x0_second : Int),'
bytes='(h1 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_s)) → (((0 : Int) ≤ (Makoto.Seq.get x0_s w0)) ∧ ((Makoto.Seq.get x0_s w0) ≤ (255 : Int))))) →'
first='(MakotoPkg.m_bytes.sf_step x0_s x0_a x0_n)'
prior="$first ↔ ((∀ b3_j : Int, ((x0_p ≤ b3_j) ∧ (b3_j < x0_lim)) → (((128 : Int) ≤ (Makoto.Seq.get x0_s b3_j)) ∧ ((Makoto.Seq.get x0_s b3_j) ≤ (191 : Int)))) ∧ (MakotoPkg.m_bytes.sf_step x0_s x0_lim x0_n))"
after="$first ↔ ((∀ b0_i : Int, ((x0_next ≤ b0_i) ∧ (b0_i < x0_lim)) → (((128 : Int) ≤ (Makoto.Seq.get x0_s b0_i)) ∧ ((Makoto.Seq.get x0_s b0_i) ≤ (191 : Int)))) ∧ (MakotoPkg.m_bytes.sf_step x0_s x0_lim x0_n))"
reject='(false = true) ↔ (MakotoPkg.m_bytes.sf_ok x0_s x0_a x0_n)'
advance="$vars
  $bytes
  (h2 : $prior) →
  (h3 : x0_j = x0_p) →
  (h4 : x0_v = (Makoto.Seq.get x0_s x0_j)) →
  (h5 : x0_p < x0_lim) →"
consume="$advance
  (h6 : x0_v = (191 : Int)) →
  (h7 : x0_next = (x0_p + (1 : Int))) →
  $after"
claim 0 consume "$consume"
claim 3 skipped "$(printf '%s' "$consume" | sed '/(h7 :/s/1 : Int/2 : Int/')"
claim 3 wrong_interval "$(printf '%s' "$consume" | sed '/(h2 :/s/x0_lim/x0_n/g')"
claim 3 bad_byte "$(printf '%s' "$consume" | sed '/(h6 :/s/191/192/')"
claim 3 unlinked "$(printf '%s' "$consume" | sed '/(h3 :/d')"
claim 3 changed_bound "$(printf '%s' "$consume" | sed '/(h2 :/s/191/192/')"
wrong="$advance
  (h6 : x0_v = (127 : Int)) →
  $reject"
claim 0 offending "$wrong"
claim 3 inside_range "$(printf '%s' "$wrong" | sed '/(h6 :/s/127/128/')"
claim 3 empty_tail "$(printf '%s' "$wrong" | sed '/(h5 :/s/</≤/')"
claim 3 unrelated_start "$(printf '%s' "$wrong" | sed '/(h2 :/s/x0_a/x0_p/')"
block="$vars
  $bytes
  (h2 : (((0 : Int) ≤ x0_a) ∧ (x0_a ≤ x0_p)) ∧ (x0_n ≤ (Makoto.Seq.len x0_s))) →
  (h3 : $first ↔ (MakotoPkg.m_bytes.sf_step x0_s x0_p x0_n)) →
  (h4 : x0_j = x0_p) →
  (h5 : x0_v = (Makoto.Seq.get x0_s x0_j)) →
  (h6 : x0_next = (x0_p + (1 : Int))) →
  (h7 : x0_second = (Makoto.Seq.get x0_s x0_next)) →
  (h8 : x0_v = (224 : Int)) →
  (h9 : x0_lim = (x0_next + (2 : Int))) →
  (h10 : x0_n = x0_lim) →"
entry="$block
  (h11 : x0_second = (160 : Int)) →
  $after"
claim 0 entry "$entry"
claim 3 second_invalid "$(printf '%s' "$entry" | sed '/(h11 :/s/160/159/')"
claim 3 too_short "$(printf '%s' "$entry" | sed '/(h9 :/s/2 : Int/1 : Int/')"
claim 3 wrong_lead "$(printf '%s' "$entry" | sed '/(h8 :/s/224/192/')"
claim 3 unbounded_end "$(printf '%s' "$entry" | sed '/(h10 :/d')"
claim 3 lost_equivalence "$(printf '%s' "$entry" | sed '/(h3 :/d')"
failure="$block
  (h11 : x0_second = (159 : Int)) →
  $reject"
claim 0 exclusion "$failure"
claim 3 second_allowed "$(printf '%s' "$failure" | sed '/(h11 :/s/159/160/')"
claim 3 other_read "$(printf '%s' "$failure" | sed '/(h7 :/s/x0_next/x0_a/')"
defs=$(printf '%s' "$base" | sed 's/x0_b < (160 : Int)/x0_b < (159 : Int)/')
defs="$defs
"
claim 3 changed_table "$failure"
defs=$(printf '%s' "$base" | sed 's/then (2 : Int) else (3 : Int)/then (1 : Int) else (3 : Int)/')
defs="$defs
"
claim 3 changed_count "$entry"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Continuation byte controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = b0b56958c070b09e74efe2118581684c0712174104b579dd2e8e702e2a613a1c ]
    grep -q '^total 2804 .* open 229$' "$tmp/out"
    echo 'Matched the ordered list of 229 open Norito statements.'
fi
