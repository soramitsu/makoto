#!/bin/sh
# Check three-valued evaluation on pinned declaration inputs.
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
    "$derive" archive-coverage-v4 "$1" "$2" >"$tmp/out" || code=$?
    if [ "$code" != "$3" ]; then
        echo "Unexpected status $code for $4" >&2
        cat "$tmp/out" >&2
        exit 1
    fi
}
defs='namespace MakotoPkg

structure m_sample.T_Cell where
  f_set : Bool
  f_value : Int

def m_sample.sf_ready : MakotoPkg.m_sample.T_Cell :=
  ({ f_set := true, f_value := (7 : Int) } : MakotoPkg.m_sample.T_Cell)

def m_sample.sf_count (x0_ok : Bool) (x0_a : Int) (x0_b : Int) : Prop :=
  ((x0_ok = true) → (x0_a < x0_b)) ∧ ((x0_ok = false) → (x0_a = x0_b))

def m_sample.sf_cell (x0_cell : MakotoPkg.m_sample.T_Cell) (x0_n : Int) : Prop :=
  ((x0_cell.f_set = true) ↔ (x0_n > (0 : Int))) ∧ ((x0_cell.f_set = true) → (x0_cell.f_value = x0_n))

def m_sample.sf_missing (x0_n : Int) : Prop :=
  ∃ b0_k : Int, b0_k = x0_n

end MakotoPkg
'
claim() {
    printf '%s\000sample::goal#d.example.1\000%s\000' "$defs" "$3" > "$tmp/input"
    run "$tmp/input" "$(pin "$tmp/input")" "$1" "$2"
    if [ "$1" = 3 ]; then
        grep -qx 'open sample::goal#d.example.1' "$tmp/out"
    else
        grep -q '^total 1 .* open 0$' "$tmp/out"
    fi
}
claim 0 true-guard 'MakotoPkg.m_sample.sf_count true (1 : Int) (7 : Int)'
claim 3 true-guard-wrong 'MakotoPkg.m_sample.sf_count true (7 : Int) (1 : Int)'
claim 0 false-guard 'MakotoPkg.m_sample.sf_count false (1 : Int) (1 : Int)'
claim 3 false-guard-wrong 'MakotoPkg.m_sample.sf_count false (1 : Int) (7 : Int)'
claim 0 negated '¬(MakotoPkg.m_sample.sf_count true (7 : Int) (1 : Int))'
claim 3 negated-wrong '¬(MakotoPkg.m_sample.sf_count false (7 : Int) (7 : Int))'
claim 0 cell 'MakotoPkg.m_sample.sf_cell MakotoPkg.m_sample.sf_ready (7 : Int)'
grep -q ' models 1 ' "$tmp/out"
claim 3 changed-value 'MakotoPkg.m_sample.sf_cell MakotoPkg.m_sample.sf_ready (8 : Int)'
claim 3 changed-flag 'MakotoPkg.m_sample.sf_cell ({ f_set := false, f_value := (7 : Int) } : MakotoPkg.m_sample.T_Cell) (7 : Int)'
claim 3 unrecognized 'MakotoPkg.m_sample.sf_missing (7 : Int)'
claim 3 unrecognized-negative '¬(MakotoPkg.m_sample.sf_missing (7 : Int))'
claim 3 both-unknown '(MakotoPkg.m_sample.sf_missing (7 : Int)) ↔ (MakotoPkg.m_sample.sf_missing (8 : Int))'
claim 3 negated-unknown '¬((MakotoPkg.m_sample.sf_missing (7 : Int)) ∧ (MakotoPkg.m_sample.sf_count true (1 : Int) (2 : Int)))'
claim 0 independent-negative '¬((MakotoPkg.m_sample.sf_missing (7 : Int)) ∧ (MakotoPkg.m_sample.sf_count true (2 : Int) (1 : Int)))'
claim 3 unknown-premise '(MakotoPkg.m_sample.sf_missing (7 : Int)) → (MakotoPkg.m_sample.sf_count true (2 : Int) (1 : Int))'
claim 0 true-consequent '(MakotoPkg.m_sample.sf_missing (7 : Int)) → (MakotoPkg.m_sample.sf_count true (1 : Int) (2 : Int))'
claim 0 true-disjunction '(MakotoPkg.m_sample.sf_count false (1 : Int) (1 : Int)) ∨ (MakotoPkg.m_sample.sf_missing (7 : Int))'
claim 3 false-disjunction '(MakotoPkg.m_sample.sf_count false (1 : Int) (2 : Int)) ∨ (MakotoPkg.m_sample.sf_missing (7 : Int))'
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Model archive controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 327d68908938777cc6ee074c6b7596e4da0283079bee3ac9ef031da5c67e921c ]
    grep -q '^total 2804 .* open 701$' "$tmp/out"
    echo 'Matched the ordered list of 701 open Norito statements.'
fi
