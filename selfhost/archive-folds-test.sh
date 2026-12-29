#!/bin/sh
# Exercise recursive folds over concrete byte slices and bounded table lookups.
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
    "$derive" archive-coverage-v22 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* folds 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

def m_sample.sf_index (x0_n : Int) : Int :=
  Makoto.Seq.get ([(6 : Int), (11 : Int)] : List Int) (Makoto.band (64 : Nat) false x0_n (1 : Int))

def m_sample.sf_next (x0_w : Int) (x0_v : Int) : Int :=
  Makoto.bxor (64 : Nat) false (x0_w / (2 : Int)) (MakotoPkg.m_sample.sf_index x0_v)

def m_sample.sf_fold (x0_seq : List Int) (x0_l : Int) (x0_h : Int) : Int :=
  @dite Int ((∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_seq)) → (((0 : Int) ≤ (Makoto.Seq.get x0_seq w0)) ∧ ((Makoto.Seq.get x0_seq w0) ≤ (255 : Int))))) ∧ (((0 : Int) ≤ x0_l) ∧ ((x0_l ≤ x0_h) ∧ (x0_h ≤ (Makoto.Seq.len x0_seq))))) (Classical.propDecidable _) (fun g0 => if c1 : x0_h = x0_l then (0 : Int) else (MakotoPkg.m_sample.sf_next (MakotoPkg.m_sample.sf_fold x0_seq x0_l (x0_h - (1 : Int))) (Makoto.Seq.get x0_seq (x0_h - (1 : Int))))) (fun g0 => (0 : Int))
termination_by ((x0_h - x0_l) + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_sample.sf_start (x0_init : Int) (x0_seq : List Int) (x0_l : Int) (x0_h : Int) : Int :=
  @dite Int (((((0 : Int) ≤ x0_init) ∧ (x0_init ≤ (18446744073709551615 : Int))) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len x0_seq)) → (((0 : Int) ≤ (Makoto.Seq.get x0_seq w0)) ∧ ((Makoto.Seq.get x0_seq w0) ≤ (255 : Int)))))) ∧ (((0 : Int) ≤ x0_l) ∧ ((x0_l ≤ x0_h) ∧ (x0_h ≤ (Makoto.Seq.len x0_seq))))) (Classical.propDecidable _) (fun g0 => if c1 : x0_h = x0_l then x0_init else (MakotoPkg.m_sample.sf_next (MakotoPkg.m_sample.sf_start x0_init x0_seq x0_l (x0_h - (1 : Int))) (Makoto.Seq.get x0_seq (x0_h - (1 : Int))))) (fun g0 => (0 : Int))
termination_by ((x0_h - x0_l) + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
'
defs=$base
data='([(2 : Int), (1 : Int), (0 : Int)] : List Int)'
start='MakotoPkg.m_sample.sf_start (8 : Int)'
call="($start $data (1 : Int) (3 : Int))"
goal="$call = (1 : Int)"
claim 0 fold "$goal"
claim 0 from-zero "(MakotoPkg.m_sample.sf_fold $data (1 : Int) (3 : Int)) = (3 : Int)"
claim 0 empty "($start $data (2 : Int) (2 : Int)) = (8 : Int)"
claim 0 alias "∀ (x0_d : List Int) (cr1 : Int) (t0_0 : Int),
  (h1 : x0_d = $data) →
  (h2 : cr1 = ($start x0_d (1 : Int) (3 : Int))) →
  (h3 : t0_0 = cr1) →
  t0_0 = (1 : Int)"
claim 3 alias-negative "∀ (x0_d : List Int) (cr1 : Int),
  (h1 : x0_d = $data) →
  (h2 : (cr1 = ($start x0_d (1 : Int) (3 : Int))) ∨ True) →
  cr1 = (1 : Int)"
claim 3 order "$call = (10 : Int)"
claim 3 negative "¬($goal)"
claim 3 past-end "($start $data (1 : Int) (4 : Int)) = (1 : Int)"
claim 3 inverted "($start $data (2 : Int) (1 : Int)) = (8 : Int)"
claim 3 byte "($start ([(256 : Int)] : List Int) (0 : Int) (0 : Int)) = (8 : Int)"
claim 3 fuel "($start (List.replicate (33 : Nat) (0 : Int)) (0 : Int) (33 : Int)) = (4 : Int)"
flip() {
    defs=$(printf '%s' "$base" | sed "$2")
    defs="$defs
"
    claim 3 "$1" "$goal"
}
flip entry 's/(11 : Int)/(9 : Int)/'
flip divisor 's/x0_w \/ (2 : Int)/x0_w \/ (0 : Int)/'
flip signed 's/) false/) true/'
flip width 's/(64 : Nat)/(32 : Nat)/'
flip missing-index 's/, (11 : Int)//'
flip changed-guard 's/x0_h = x0_l/x0_h = (0 : Int)/'
flip other-branch 's/then x0_init/then (1 : Int)/'
flip wrong-read 's/get x0_seq (x0_h - (1 : Int))/get x0_seq x0_l/'
flip wrong-order 's/termination_by ((x0_h - x0_l)/termination_by ((x0_l - x0_h)/'
flip recursive 's/m_sample.sf_start x0_init x0_seq/m_sample.sf_start (1 : Int) x0_seq/'
flip bound 's/(255 : Int)/(254 : Int)/'
flip shadow 's/x0_h/x0_l/g'
flip duplicate 's/def m_sample.sf_fold /def m_sample.sf_start /'
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Bounded fold controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 5deb55e0adbf13604cc6a3b4026728e0de1116f2d7f90b5d6753035eb0bd8e8e ]
    grep -q '^total 2804 .* open 463$' "$tmp/out"
    echo 'Matched the ordered list of 463 open Norito statements.'
fi
