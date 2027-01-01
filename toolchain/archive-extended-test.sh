#!/bin/sh
# Check a guarded field write, including every earlier byte and the newly written header.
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
    "$derive" archive-coverage-v52 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* extensions 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

def m_test.sf_scope (x0_src : List Int) (x0_dst : List Int) (x0_lo : Int) (x0_hi : Int) : Prop :=
  ((((0 : Int) ≤ x0_lo) ∧ ((x0_lo ≤ x0_hi) ∧ (x0_hi ≤ (Makoto.Seq.len x0_dst)))) ∧ ((Makoto.Seq.len x0_src) = (Makoto.Seq.len x0_dst))) ∧ (∀ b7_k : Int, (((0 : Int) ≤ b7_k) ∧ (b7_k < (Makoto.Seq.len x0_src))) → (((b7_k < x0_lo) ∨ (b7_k ≥ x0_hi)) → ((Makoto.Seq.get x0_dst b7_k) = (Makoto.Seq.get x0_src b7_k))))

def m_test.sf_read (x0_data : List Int) (x0_at : Int) (x0_width : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_data)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int))))) ∧ ((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_width)) ∧ ((x0_at + x0_width) ≤ (Makoto.Seq.len x0_data)))) (Classical.propDecidable _) (fun g0 => if c1 : x0_width = (0 : Int) then (0 : Int) else ((Makoto.Seq.get x0_data x0_at) + ((256 : Int) * (MakotoPkg.m_test.sf_read x0_data (x0_at + (1 : Int)) (x0_width - (1 : Int)))))) (fun g0 => (0 : Int))
termination_by (x0_width + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_test.sf_array (x0_data : List Int) (x0_at : Int) (x0_n : Int) (x0_span : Int) : Prop :=
  (((((0 : Int) ≤ x0_at) ∧ ((0 : Int) ≤ x0_n)) ∧ (x0_span ≥ (1 : Int))) ∧ ((x0_at + (x0_n * x0_span)) ≤ (Makoto.Seq.len x0_data))) ∧ ((x0_span = (1 : Int)) ∨ (∀ b2_j : Int, (((0 : Int) ≤ b2_j) ∧ (b2_j < x0_n)) → ((MakotoPkg.m_test.sf_read x0_data (x0_at + (b2_j * x0_span)) (x0_span - (1 : Int))) = (13 : Int))))

end MakotoPkg
'
defs=$base
facts='∀ (x0_branch : Bool) (x0_src : List Int) (x1_out : List Int) (x2_out : List Int) (x3_out : List Int) (x4_out : List Int) (x0_stride : Int) (x0_at : Int) (x1_i : Int) (x2_i : Int) (x1_pos : Int) (t0_0 : Int) (t1_0 : Int) (t2_0 : Int),
  (h1 : (0 : Int) ≤ x0_at) →
  (h2 : (0 : Int) ≤ x1_i) →
  (h3 : x2_i = (x1_i + (1 : Int))) →
  (h4 : (x0_branch = true) → (x0_stride = (2 : Int))) →
  (h5 : (x0_branch = false) → (x0_stride = (1 : Int))) →
  (h6 : x1_pos = (x0_at + (x1_i * x0_stride))) →
  (h7 : t0_0 = (1 : Int)) →
  (h8 : (x0_branch = true) → (MakotoPkg.m_test.sf_scope x1_out x2_out x1_pos (x1_pos + t0_0))) →
  (h9 : (x0_branch = true) → ((MakotoPkg.m_test.sf_read x2_out x1_pos t0_0) = (13 : Int))) →
  (h10 : (x0_branch = true) → (x3_out = x2_out)) →
  (h11 : (x0_branch = false) → (x3_out = x1_out)) →
  (h12 : t1_0 = ((x0_at + ((x1_i + (1 : Int)) * x0_stride)) - (1 : Int))) →
  (h13 : x4_out = (Makoto.Seq.update x3_out t1_0 t2_0)) →
  (h14 : ((0 : Int) ≤ t1_0) ∧ (t1_0 < (Makoto.Seq.len x3_out))) →
  (h15 : ((0 : Int) ≤ x1_pos) ∧ (x1_pos ≤ (Makoto.Seq.len x1_out))) →
  (h16 : t2_0 = (Makoto.Seq.get x0_src x1_i)) →
  (h17 : x1_pos ≤ t1_0) →
  (h18 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x1_out)) → (((0 : Int) ≤ (Makoto.Seq.get x1_out w0)) ∧ ((Makoto.Seq.get x1_out w0) ≤ (255 : Int))))) →
  (h19 : (x0_branch = true) → (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x2_out)) → (((0 : Int) ≤ (Makoto.Seq.get x2_out w0)) ∧ ((Makoto.Seq.get x2_out w0) ≤ (255 : Int)))))) →
  (h20 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x4_out)) → (((0 : Int) ≤ (Makoto.Seq.get x4_out w0)) ∧ ((Makoto.Seq.get x4_out w0) ≤ (255 : Int))))) →
  '
headers="$facts(h21 : MakotoPkg.m_test.sf_array x1_out x0_at x1_i x0_stride) →
  MakotoPkg.m_test.sf_array x4_out x0_at x2_i x0_stride"
values="$facts(h21 : ∀ b2_j : Int, (((0 : Int) ≤ b2_j) ∧ (b2_j < x1_i)) → ((Makoto.Seq.get x1_out ((x0_at + ((b2_j + (1 : Int)) * x0_stride)) - (1 : Int))) = (Makoto.Seq.get x0_src b2_j))) →
  ∀ b2_j : Int, (((0 : Int) ≤ b2_j) ∧ (b2_j < x2_i)) → ((Makoto.Seq.get x4_out ((x0_at + ((b2_j + (1 : Int)) * x0_stride)) - (1 : Int))) = (Makoto.Seq.get x0_src b2_j))"
claim 0 headers "$headers"
claim 0 values "$values"
claim 3 missing-header "$(printf '%s' "$headers" | sed '/(h9 :/d')"
claim 3 wrong-header-list "$(printf '%s' "$headers" | sed '/(h9 :/s/x2_out/x1_out/')"
claim 3 wrong-width "$(printf '%s' "$headers" | sed '/(h7 :/s/(1 : Int)/(0 : Int)/')"
claim 3 wrong-value "$(printf '%s' "$headers" | sed '/(h9 :/s/(13 : Int)/(12 : Int)/')"
claim 3 wrong-branch "$(printf '%s' "$headers" | sed '/(h9 :/s/true/false/')"
claim 3 output-domain "$(printf '%s' "$headers" | sed '/(h20 :/d')"
claim 3 other-path "$(printf '%s' "$headers" | sed '/(h5 :/s/(1 : Int)/(3 : Int)/')"
claim 3 stale-array "$(printf '%s' "$headers" | sed '/(h21 :/s/x1_out/x2_out/')"
claim 3 missing-values "$(printf '%s' "$values" | sed '/(h21 :/d')"
claim 3 changed-source "$(printf '%s' "$values" | sed '/(h16 :/s/x0_src/x1_out/')"
claim 3 wrong-slot "$(printf '%s' "$values" | sed '/(h16 :/s/x1_i/x2_i/')"
claim 3 no-frame "$(printf '%s' "$values" | sed '/(h8 :/d')"
claim 3 no-store-bound "$(printf '%s' "$values" | sed '/(h14 :/d')"
defs=$(printf '%s' "$base" | sed 's/(x0_at + (1 : Int))/(x0_at + (2 : Int))/')
defs="$defs
"
claim 3 skips-element "$headers"
defs=$(printf '%s' "$base" | sed 's/(Makoto.Seq.get x0_data x0_at)/(Makoto.Seq.get x0_data x0_width)/')
defs="$defs
"
claim 3 wrong-read "$headers"
defs=$base
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Strided array write controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 6978bd8eeb0af3856e63ca269bdfa242b7da449d9caea449e01d5deb0573c573 ]
    grep -q '^total 2804 .* open 268$' "$tmp/out"
    echo 'Matched the ordered list of 268 open Norito statements.'
fi
