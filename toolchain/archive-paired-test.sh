#!/bin/sh
# Check supplied options, guarded branches and their declared result types.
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
    "$derive" archive-coverage-v37 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* paired 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

inductive m_sample.T_Mode where
  | v_Low | v_High
deriving DecidableEq

structure m_sample.T_Cell where
  f_ok : Bool
  f_count : Int
deriving DecidableEq

def m_sample.sf_is_small (x0_n : Int) : Prop :=
  @dite Prop (x0_n ≤ (2 : Int)) (Classical.propDecidable _) (fun g0 => @dite Prop (x0_n < (1 : Int)) (Classical.propDecidable _) (fun c1 => True) (fun c1 => False)) (fun g0 => False)
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

def m_sample.sf_accept (x0_flag : Bool) (x0_arg : Option MakotoPkg.m_sample.T_Cell) : Prop :=
  match x0_arg with | some b0_cell => ((b0_cell.f_ok = x0_flag) ∧ (MakotoPkg.m_sample.sf_is_small b0_cell.f_count)) | none => False

def m_sample.sf_item (x0_arg : Option Int) : Prop :=
  match x0_arg with | some b0_item => ((Makoto.Seq.get ([(3 : Int)] : List Int) b0_item) = (0 : Int)) | none => False

end MakotoPkg
'
defs=$base
mode='(Makoto.toBool (MakotoPkg.m_sample.T_Mode.v_Low ≠ MakotoPkg.m_sample.T_Mode.v_High))'
cell='({ f_ok := true, f_count := (0 : Int) } : MakotoPkg.m_sample.T_Cell)'
check="MakotoPkg.m_sample.sf_accept $mode (some $cell)"
item='MakotoPkg.m_sample.sf_item (some (1 : Int))'
high=$(printf '%s' "$check" | sed 's/(0 : Int)/(5 : Int)/')
claim 0 record "$check"
claim 0 outside "¬($high)"
claim 0 default "$item"
claim 3 changed-arm "$high"
claim 3 negated "¬($check)"
claim 3 wrong-mode "$(printf '%s' "$check" | sed 's/v_Low/v_High/')"
claim 3 wrong-flag "$(printf '%s' "$check" | sed 's/true/false/')"
claim 3 wrong-read "$(printf '%s' "$item" | sed 's/(1 : Int)/(0 : Int)/')"
claim 3 wrong-input "MakotoPkg.m_sample.sf_item (some $cell)"
claim 3 missing-input "MakotoPkg.m_sample.sf_accept $mode $cell"
claim 3 missing-argument "MakotoPkg.m_sample.sf_accept $mode (some)"
claim 3 extra-argument "$check true"
defs=$(printf '%s\n' "$base" | sed 's/fun g0 => False/fun g0 => True/')
defs="$defs
"
claim 3 changed-outside "¬($high)"
defs=$(printf '%s\n' "$base" | sed 's/| some b0_cell/| some b1_cell/')
defs="$defs
"
claim 3 unbound "$check"
defs=$(printf '%s\n' "$base" | sed 's/Option MakotoPkg.m_sample.T_Cell/Option Int/')
defs="$defs
"
claim 3 wrong-type "$check"
defs=$(printf '%s\n' "$base" | sed 's/ | none => False//')
defs="$defs
"
claim 3 missing-arm "$check"
defs=$(printf '%s\n' "$base" | sed 's/fun c1 => True/fun c2 => True/')
defs="$defs
"
claim 3 changed-binder "$check"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Option argument controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 2f365eb7106aa42a9e74f4af6b8f95803ed2474b9e36856c43a98a709f08e355 ]
    grep -q '^total 2804 .* open 333$' "$tmp/out"
    echo 'Matched the ordered list of 333 open Norito statements.'
fi
