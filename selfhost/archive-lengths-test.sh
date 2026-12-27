#!/bin/sh
# Check fixed list shapes under guarded countdown, writes and reconstruction.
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
    "$derive" archive-coverage-v23 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* lengths 1 open 0$' "$tmp/out"
    fi
}
shape() {
    printf '%s' "((Makoto.Seq.len $1) = (2 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (2 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get $1 w0)) ∧ ((Makoto.Seq.get $1 w0) ≤ (3 : Int)))))"
}
input=$(shape x0_s)
guard='((0 : Int) ≤ x0_n) ∧ (x0_n ≤ (2 : Int))'
prev='MakotoPkg.m_sample.sf_walk x0_s (x0_n - (1 : Int))'
header='(x0_s : List Int) (x0_n : Int)'
step="(Makoto.Seq.update ($prev) (x0_n - (1 : Int)) (3 : Int))"
copy="([Makoto.Seq.get ($prev) (1 : Int), (0 : Int)] : List Int)"
declare_walk() {
    base="namespace MakotoPkg

def m_sample.sf_walk $header : List Int :=
  @dite (List Int) (($input) ∧ ($guard)) (Classical.propDecidable _) (fun g0 => if c1 : x0_n = (0 : Int) then x0_s else $1) (fun g0 => ([] : List Int))
termination_by (x0_n + (1 : Int)).toNat
decreasing_by makoto_decreasing

end MakotoPkg
"
    defs=$base
}
check_walk() {
    claim "$1" "$2" "∀ $header,
  (h1 : $input) →
  (h2 : $4) →
  $(shape "(if x0_n = (0 : Int) then x0_s else $3)")"
}
flip() {
    defs=$(printf '%s' "$base" | sed "$2")
    defs="$defs
"
    check_walk 3 "$1" "$3" "$guard"
}
declare_walk "$step"
check_walk 0 step "$step" "$guard"
check_walk 3 missing "$step" 'True'
check_walk 3 weak "$step" "($guard) ∨ True"
check_walk 3 too-large "(Makoto.Seq.update ($prev) (0 : Int) (4 : Int))" "$guard"
check_walk 3 wrong-read "([Makoto.Seq.get ($prev) (2 : Int), (0 : Int)] : List Int)" "$guard"
check_walk 3 wrong-size "([Makoto.Seq.get ($prev) (0 : Int)] : List Int)" "$guard"
check_walk 3 wrong-term '(Makoto.Seq.update (MakotoPkg.m_sample.sf_walk x0_s x0_n) (0 : Int) (2 : Int))' "$guard"
flip bound 's/(3 : Int))/(4 : Int))/g' "$step"
flip orientation 's/x0_n = (0 : Int)/(0 : Int) = x0_n/' "$step"
flip measure 's/termination_by (x0_n/termination_by ((0 : Int)/' "$step"
flip changed-argument 's/sf_walk x0_s (x0_n/sf_walk ([] : List Int) (x0_n/' "$step"
flip changed-step 's/x0_n - (1 : Int)/x0_n - (2 : Int)/g' "$step"
flip empty-seed 's/then x0_s/then ([] : List Int)/' "$step"
flip changed-domain 's/x0_n ≤ (2 : Int)/x0_n ≤ (1 : Int)/' "$step"
declare_walk "(let b3_s : List Int := $prev; let b4_x : Int := Makoto.Seq.get b3_s (1 : Int); ([b4_x, (0 : Int)] : List Int))"
check_walk 0 gather "$copy" "$guard"
flip bad-member 's/b3_s (1 : Int)/b3_s (2 : Int)/' "$copy"
flip shadow 's/; (\[b4_x/; let b4_x : Int := (55 : Int); ([b4_x/' "$copy"
flip greater 's/\[b4_x, (0 : Int)/[b4_x, (55 : Int)/' "$copy"
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'List refinement controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 1918289b83a6f2a02ea660aab6372cd53663815fd02393c40fd86393bc681326 ]
    grep -q '^total 2804 .* open 454$' "$tmp/out"
    echo 'Matched the ordered list of 454 open Norito statements.'
fi
