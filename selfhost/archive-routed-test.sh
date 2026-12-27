#!/bin/sh
# Check disjoint accesses and guarded buffer equations.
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
    "$derive" archive-coverage-v61 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* routed 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

def m_sample.sf_span (x0_before : List Int) (x0_after : List Int) (x0_at : Int) (x0_next : Int) : Prop :=
  ((((0 : Int) ≤ x0_at) ∧ ((x0_at ≤ x0_next) ∧ (x0_next ≤ (Makoto.Seq.len x0_after)))) ∧ ((Makoto.Seq.len x0_before) = (Makoto.Seq.len x0_after))) ∧ (∀ b4_i : Int, (((0 : Int) ≤ b4_i) ∧ (b4_i < (Makoto.Seq.len x0_before))) → (((b4_i < x0_at) ∨ (b4_i ≥ x0_next)) → ((Makoto.Seq.get x0_after b4_i) = (Makoto.Seq.get x0_before b4_i))))

end MakotoPkg
'
defs=$base
prefix='∀ (x0_n : Int) (t1_0 : Int) (x0_src : List Int) (x1_dst : List Int) (x0_idx : Int),
  (h1 : t1_0 = x0_n) →
  (h2 : ∀ b0_k : Int, (((0 : Int) ≤ b0_k) ∧ (b0_k < (4 : Int))) → ((Makoto.Seq.get x0_src ((2 : Int) + b0_k)) = (t1_0 + b0_k))) →
  (h3 : x0_idx = (6 : Int)) →
  (h4 : x1_dst = (Makoto.Seq.update x0_src x0_idx (11 : Int))) →
  ∀ b1_j : Int, (((0 : Int) ≤ b1_j) ∧ (b1_j < (4 : Int))) → ((Makoto.Seq.get x1_dst ((2 : Int) + b1_j)) = (x0_n + b1_j))'
claim 0 fixed "$prefix"
claim 3 changed_value "$(printf '%s' "$prefix" | sed '/(h1 :/s/x0_n/(0 : Int)/')"
claim 3 clobbered "$(printf '%s' "$prefix" | sed '/(h3 :/s/6 : Int/5 : Int/')"
claim 3 smaller_guard "$(printf '%s' "$prefix" | sed '/(h2 :/s/4 : Int/3 : Int/')"
claim 3 different_shift "$(printf '%s' "$prefix" | sed '/(h2 :/s/2 : Int/3 : Int/')"
claim 3 conditional_alias "$(printf '%s' "$prefix" | sed '/(h1 :/s/t1_0 = x0_n/((t1_0 = x0_n) ∨ (t1_0 = (7 : Int)))/')"
atomic='∀ (x0_buf : List Int) (x0_tmp : List Int) (cw3_0 : List Int) (cr3 : Option Int) (t0_0 : Option Int) (x0_code : Option Int) (x1_buf : List Int),
  (h1 : x0_buf = (List.replicate (9 : Nat) (19 : Int))) →
  (h2 : match cr3 with | some b0_k => (b0_k = (7 : Int)) | none => ((cw3_0 = x0_buf) ∧ ((0 : Int) ≤ (Makoto.Seq.len cw3_0)))) →
  (h3 : t0_0 = cr3) →
  (h4 : x1_buf = cw3_0) →
  (h5 : x0_code = t0_0) →
  (h6 : x0_code = (none : Option Int)) →
  ∀ b0_i : Int, (((0 : Int) ≤ b0_i) ∧ (b0_i < (Makoto.Seq.len x1_buf))) → ((Makoto.Seq.get x1_buf b0_i) = (19 : Int))'
claim 0 failure "$atomic"
claim 3 different_initial "$(printf '%s' "$atomic" | sed '/(h1 :/s/19 : Int/29 : Int/')"
claim 3 no_absence "$(printf '%s' "$atomic" | sed '/(h6 :/d')"
claim 3 unrelated_return "$(printf '%s' "$atomic" | sed '/(h3 :/d')"
claim 3 disjunction "$(printf '%s' "$atomic" | sed '/(h2 :/s/∧/∨/')"
claim 3 other_buffer "$(printf '%s' "$atomic" | sed '/(h2 :/s/x0_buf/x0_tmp/')"
claim 3 wrapped_index "$(printf '%s' "$atomic" | sed 's/Seq.get x1_buf b0_i/Seq.get x1_buf (b0_i + (1 : Int))/')"
shift='∀ (x0_src : List Int) (x0_buf : List Int) (x0_dst : List Int) (x0_at : Int) (x0_next : Int) (x0_cap : Int) (x0_delta : Int) (x0_read : Int) (x0_write : Int) (x0_val : Int),
  (h1 : ((0 : Int) ≤ x0_at) ∧ (x0_at < (Makoto.Seq.len x0_buf))) →
  (h2 : x0_next = (x0_at + (1 : Int))) →
  (h3 : (0 : Int) ≤ x0_delta) →
  (h4 : MakotoPkg.m_sample.sf_span x0_src x0_buf (x0_next + x0_delta) (x0_cap + x0_delta)) →
  (h5 : ∀ b1_idx : Int, ((x0_next ≤ b1_idx) ∧ (b1_idx < x0_cap)) → ((Makoto.Seq.get x0_buf (b1_idx + x0_delta)) = (Makoto.Seq.get x0_src b1_idx))) →
  (h6 : x0_read = x0_at) →
  (h7 : x0_val = (Makoto.Seq.get x0_buf x0_read)) →
  (h8 : x0_write = (x0_at + x0_delta)) →
  (h9 : ((0 : Int) ≤ x0_write) ∧ (x0_write < (Makoto.Seq.len x0_buf))) →
  (h10 : x0_dst = (Makoto.Seq.update x0_buf x0_write x0_val)) →
  ∀ b0_k : Int, ((x0_at ≤ b0_k) ∧ (b0_k < x0_cap)) → ((Makoto.Seq.get x0_dst (b0_k + x0_delta)) = (Makoto.Seq.get x0_src b0_k))'
claim 0 shifted "$shift"
claim 3 gap "$(printf '%s' "$shift" | sed '/(h2 :/s/1 : Int/2 : Int/')"
claim 3 wrong_direction "$(printf '%s' "$shift" | sed '/(h3 :/d')"
claim 3 no_frame "$(printf '%s' "$shift" | sed '/(h4 :/d')"
claim 3 wrong_prior "$(printf '%s' "$shift" | sed '/(h5 :/s/x0_buf/x0_src/')"
claim 3 wrong_read "$(printf '%s' "$shift" | sed '/(h6 :/s/x0_at/x0_next/')"
claim 3 wrong_write "$(printf '%s' "$shift" | sed '/(h8 :/s/x0_at/x0_next/')"
claim 3 unrelated_store "$(printf '%s' "$shift" | sed '/(h10 :/s/x0_val/x0_delta/')"
defs=$(printf '%s' "$base" | sed 's/≥/≤/')
defs="$defs
"
claim 3 changed_frame "$shift"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Buffer equality controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 2cb718fac9736aeb67de61b1e3ad60b18a85cb319b145ccd3efc854b054ca39a ]
    grep -q '^total 2804 .* open 237$' "$tmp/out"
    echo 'Matched the ordered list of 237 open Norito statements.'
fi
