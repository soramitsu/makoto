#!/bin/sh
# Check the guarded domain rules, including both finite branches and integer product bounds.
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
    "$derive" archive-coverage-v7 "$1" "$2" >"$tmp/out" || code=$?
    if [ "$code" != "$3" ]; then
        echo "Unexpected status $code for $4" >&2
        cat "$tmp/out" >&2
        exit 1
    fi
}
defs='namespace MakotoPkg

inductive m_sample.T_Choice where
  | v_A | v_B | v_C
deriving DecidableEq

def m_sample.sf_size (x0_mode : MakotoPkg.m_sample.T_Choice) : Int :=
  match x0_mode with | MakotoPkg.m_sample.T_Choice.v_A => (1 : Int) | MakotoPkg.m_sample.T_Choice.v_B => (2 : Int) | MakotoPkg.m_sample.T_Choice.v_C => (9 : Int)

def m_sample.sf_after (x0_a : Int) (x0_b : Int) (x0_data : List Int) : Prop :=
  (x0_a < x0_b) ∧ (x0_b ≤ (Makoto.Seq.len x0_data))

end MakotoPkg
'
claim() {
    printf '%s\000sample::goal#d.spec_wf.1\000%s\000' "$defs" "$3" > "$tmp/input"
    run "$tmp/input" "$(pin "$tmp/input")" "$1" "$2"
    if [ "$1" = 3 ]; then
        grep -qx 'open sample::goal#d.spec_wf.1' "$tmp/out"
    else
        grep -q '^total 1 .* open 0$' "$tmp/out"
    fi
}
claim 0 nonnegative '∀ (x0_data : List Int),
  (0 : Int) ≤ (Makoto.Seq.len x0_data)'
claim 3 empty '∀ (x0_data : List Int),
  (0 : Int) < (Makoto.Seq.len x0_data)'
claim 0 literal '∀ (x0_i : Int),
  (h1 : x0_i < (2 : Int)) →
  x0_i < (Makoto.Seq.len ([(0 : Int), (0 : Int)] : List Int))'
claim 3 shorter '∀ (x0_i : Int),
  (h1 : x0_i < (2 : Int)) →
  x0_i < (Makoto.Seq.len ([(0 : Int)] : List Int))'
claim 0 positive '∀ (x0_a : Int) (x0_b : Int) (x0_data : List Int),
  (h1 : (MakotoPkg.m_sample.sf_after x0_a x0_b x0_data) ∧ (x0_a = x0_a)) →
  x0_a < (Makoto.Seq.len x0_data)'
grep -q ' domains 1 ' "$tmp/out"
claim 3 disjunction '∀ (x0_a : Int) (x0_b : Int) (x0_data : List Int),
  (h1 : (MakotoPkg.m_sample.sf_after x0_a x0_b x0_data) ∨ (x0_a = x0_a)) →
  x0_a < (Makoto.Seq.len x0_data)'
claim 3 implication '∀ (x0_a : Int) (x0_b : Int) (x0_data : List Int),
  (h1 : (x0_a < x0_b) → (MakotoPkg.m_sample.sf_after x0_a x0_b x0_data)) →
  x0_a < (Makoto.Seq.len x0_data)'
claim 3 reversed '∀ (x0_a : Int) (x0_b : Int) (x0_data : List Int),
  (h1 : (MakotoPkg.m_sample.sf_after x0_b x0_a x0_data) ∧ (x0_a = x0_a)) →
  x0_a < (Makoto.Seq.len x0_data)'
prefix='∀ (x0_mode : MakotoPkg.m_sample.T_Choice) (x0_data : List Int),
  (h1 : (Makoto.Seq.len x0_data) = (9 : Int)) →
  '
claim 0 all-choices "$prefix"'(MakotoPkg.m_sample.sf_size x0_mode) ≤ (Makoto.Seq.len x0_data)'
grep -q ' domains 1 ' "$tmp/out"
claim 3 last-choice "$prefix"'(MakotoPkg.m_sample.sf_size x0_mode) < (Makoto.Seq.len x0_data)'
claim 3 other-choice "$prefix"'((MakotoPkg.m_sample.sf_size x0_mode) ≠ (2 : Int)) ∧ ((0 : Int) ≤ (Makoto.Seq.len x0_data))'
claim 3 unknown-mapping "$prefix"'(MakotoPkg.m_sample.sf_size_other x0_mode) ≤ (Makoto.Seq.len x0_data)'
claim 0 both-values "$prefix"'(if x0_mode = MakotoPkg.m_sample.T_Choice.v_A then (8 : Int) else (9 : Int)) ≤ (Makoto.Seq.len x0_data)'
claim 3 alternative "$prefix"'(if x0_mode = MakotoPkg.m_sample.T_Choice.v_A then (8 : Int) else (10 : Int)) ≤ (Makoto.Seq.len x0_data)'
claim 3 first-value "$prefix"'(if x0_mode = MakotoPkg.m_sample.T_Choice.v_A then (10 : Int) else (9 : Int)) ≤ (Makoto.Seq.len x0_data)'
product() {
    claim "$1" "$2" "∀ (x0_data : List Int) (x0_at : Int) (x0_count : Int) (x0_step : Int) (b0_i : Int),
  (h1 : ((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_count)) ∧ (x0_step ≥ ($3 : Int))) ∧ ((x0_at + (x0_count * x0_step)) ≤ (Makoto.Seq.len x0_data))) →
  (h2 : ((0 : Int) ≤ b0_i) $4 (b0_i $5 x0_count)) →
  (((0 : Int) ≤ (x0_at + (b0_i * x0_step))) ∧ ((0 : Int) ≤ (x0_step - (1 : Int)))) ∧ (((x0_at + (b0_i * x0_step)) + (x0_step - (1 : Int))) ≤ (Makoto.Seq.len x0_data))"
}
product 0 positive-step 1 '∧' '<'
grep -q ' domains 1 ' "$tmp/out"
product 3 zero-step 0 '∧' '<'
product 3 inclusive-end 1 '∧' '≤'
product 3 missing-guard 1 '∨' '<'
product 3 implication 1 '→' '<'
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Domain controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 52a7c0b7a7b72ca68fe095b1c7f6c48c7f7f10c2707c4895125d6e4b67892f3e ]
    grep -q '^total 2804 .* open 643$' "$tmp/out"
    echo 'Matched the ordered list of 643 open Norito statements.'
fi
