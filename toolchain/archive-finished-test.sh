#!/bin/sh
# Check array return positions, element correspondences and a mismatched header.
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
    "$derive" archive-coverage-v53 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* completed 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

inductive m_test.T_Layout where
  | v_Wide | v_Short | v_Unit
deriving DecidableEq
instance : Inhabited MakotoPkg.m_test.T_Layout := ⟨MakotoPkg.m_test.T_Layout.v_Wide⟩

def m_test.sf_step (x0_layout : MakotoPkg.m_test.T_Layout) : Int :=
  match x0_layout with | MakotoPkg.m_test.T_Layout.v_Wide => (6 : Int) | MakotoPkg.m_test.T_Layout.v_Short => (3 : Int) | MakotoPkg.m_test.T_Layout.v_Unit => (1 : Int)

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
step='(MakotoPkg.m_test.sf_step x0_layout)'
size='(Makoto.Seq.len x0_bytes)'
vars='∀ (x0_data : List Int) (x0_bytes : List Int) (x0_at : Int) (x0_layout : MakotoPkg.m_test.T_Layout) (x0_span : Int) (x0_count : Int) (x0_end : Int) (x0_seen : Int) (x0_reply : Option Int)'
head="$vars (x0_old : List Int) (x0_flag : Bool),
  (h0 : x0_span = $step) →
  (h1 : x0_count = $size) →
  (h2 : x0_end = (x0_at + (x0_count * x0_span))) →
  (h3 : x0_reply = (some x0_end)) →"
scope='MakotoPkg.m_test.sf_scope x0_old x0_data x0_at'
prior='MakotoPkg.m_test.sf_array x0_data x0_at'
at='((x0_at + ((b4_j + (1 : Int)) * x0_span)) - (1 : Int))'
last="((x0_at + ((b5_j + (1 : Int)) * $step)) - (1 : Int))"
interval='∀ b4_j : Int, (((0 : Int) ≤ b4_j) ∧ (b4_j < x0_count)) →'
result="∀ b5_j : Int, (((0 : Int) ≤ b5_j) ∧ (b5_j < $size)) →"
position="(b0_n = (x0_at + ($size * $step)))"
written="$head
  (h4 : $scope x0_end) →
  (h5 : $prior x0_count x0_span) →
  (h6 : $interval ((Makoto.Seq.get x0_data $at) = (Makoto.Seq.get x0_bytes b4_j))) →
  match x0_reply with | some b0_n => (((($scope b0_n) ∧ $position) ∧ ($prior $size $step)) ∧ ($result ((Makoto.Seq.get x0_data $last) = (Makoto.Seq.get x0_bytes b5_j)))) | none => (x0_count = x0_seen)"
claim 0 written "$written"
claim 3 stale_return "$(printf '%s' "$written" | sed 's/some x0_end/some x0_seen/')"
claim 3 missing_count "$(printf '%s' "$written" | sed '/(h1 :/d')"
claim 3 different_value "$(printf '%s' "$written" | sed 's/x0_bytes b5_j/x0_old b5_j/')"
claim 3 changed_location "$(printf '%s' "$written" | sed 's/b5_j + (1 : Int)/b5_j + (2 : Int)/')"
claim 3 missing_header "$(printf '%s' "$written" | sed '/(h5 :/d')"
read="$head
  (h4 : (0 : Int) ≤ x0_at) →
  (h5 : (0 : Int) ≤ x0_count) →
  (h6 : x0_end ≤ (Makoto.Seq.len x0_data)) →
  (h7 : x0_span ≥ (1 : Int)) →
  (h8 : (x0_flag = true) → ($prior ((x0_seen - x0_at) / x0_span) x0_span)) →
  (h9 : (x0_flag = false) → (x0_span = (1 : Int))) →
  (h10 : (x0_flag = true) → (x0_seen = x0_end)) →
  (h11 : $interval ((Makoto.Seq.get x0_bytes b4_j) = (Makoto.Seq.get x0_data $at))) →
  match x0_reply with | some b0_n => ((((x0_at ≤ b0_n) ∧ $position) ∧ ($prior $size $step)) ∧ ($result ((Makoto.Seq.get x0_bytes b5_j) = (Makoto.Seq.get x0_data $last)))) | none => (x0_count = x0_seen)"
claim 0 read "$read"
claim 3 no_unit "$(printf '%s' "$read" | sed '/(h9 :/d')"
claim 3 truncated "$(printf '%s' "$read" | sed '/(h10 :/d')"
claim 3 out_of_bounds "$(printf '%s' "$read" | sed '/(h6 :/d')"
claim 3 no_elements "$(printf '%s' "$read" | sed '/(h11 :/d')"
failed="$vars (x0_width : Int) (x0_n : Int) (x0_delta : Int),
  (h0 : x0_span = $step) →
  (h1 : x0_count = $size) →
  (h2 : x0_delta = (x0_count * x0_span)) →
  (h3 : x0_end = (x0_at + x0_delta)) →
  (h4 : x0_reply = (none : Option Int)) →
  (h5 : $prior ((x0_seen - x0_at) / x0_span) x0_span) →
  (h6 : ((x0_end - x0_seen) % x0_span) = (0 : Int)) →
  (h7 : (x0_at ≤ x0_seen) ∧ (x0_seen < x0_end)) →
  (h8 : x0_span > (1 : Int)) →
  (h9 : x0_width = (x0_span - (1 : Int))) →
  (h10 : x0_n = (MakotoPkg.m_test.sf_read x0_data x0_seen x0_width)) →
  (h11 : x0_n ≠ (13 : Int)) →
  match x0_reply with | some b0_n => (x0_at = b0_n) | none => ((x0_bytes = x0_bytes) ∧ ((x0_at > x0_end) ∨ (¬($prior $size $step))))"
claim 0 mismatched "$failed"
claim 3 no_alignment "$(printf '%s' "$failed" | sed '/(h6 :/d')"
claim 3 unit_stride "$(printf '%s' "$failed" | sed '/(h8 :/d')"
claim 3 wrong_slot "$(printf '%s' "$failed" | sed 's/sf_read x0_data x0_seen/sf_read x0_data x0_end/')"
claim 3 wrong_literal "$(printf '%s' "$failed" | sed 's/≠ (13 : Int)/≠ (7 : Int)/')"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Array result controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = dd2c847842d9802f30d9760282522e4ff126a0f985ab76d68305ca6cfc37603d ]
    grep -q '^total 2804 .* open 265$' "$tmp/out"
    echo 'Matched the ordered list of 265 open Norito statements.'
fi
