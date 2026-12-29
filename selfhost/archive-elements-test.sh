#!/bin/sh
# Check every residue modulus and the exact list length for fixed-width list results without evaluating either input.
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
    "$derive" archive-coverage-v145 "$1" "$2" >"$tmp/out" || code=$?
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
        grep -q '^total 1 .* elements 1 open 0$' "$tmp/out"
    fi
}
base='namespace MakotoPkg

def m_words.sf_small (x0_input : List Int) (x0_other : List Int) : List Int :=
  ([(Makoto.Seq.get x0_input (0 : Int)) % (4294967296 : Int), (Makoto.Seq.get x0_input (1 : Int)) % (4294967296 : Int), (Makoto.Seq.get x0_input (2 : Int)) % (4294967296 : Int), (Makoto.Seq.get x0_input (3 : Int)) % (4294967296 : Int), (Makoto.Seq.get x0_input (4 : Int)) % (4294967296 : Int), (Makoto.Seq.get x0_input (5 : Int)) % (4294967296 : Int), (Makoto.Seq.get x0_input (6 : Int)) % (4294967296 : Int), (Makoto.Seq.get x0_input (7 : Int)) % (4294967296 : Int)] : List Int)

def m_words.sf_large (x0_input : List Int) (x0_other : List Int) : List Int :=
  ([(Makoto.Seq.get x0_input (0 : Int)) % (18446744073709551616 : Int), (Makoto.Seq.get x0_input (1 : Int)) % (18446744073709551616 : Int), (Makoto.Seq.get x0_input (2 : Int)) % (18446744073709551616 : Int), (Makoto.Seq.get x0_input (3 : Int)) % (18446744073709551616 : Int), (Makoto.Seq.get x0_input (4 : Int)) % (18446744073709551616 : Int), (Makoto.Seq.get x0_input (5 : Int)) % (18446744073709551616 : Int), (Makoto.Seq.get x0_input (6 : Int)) % (18446744073709551616 : Int), (Makoto.Seq.get x0_input (7 : Int)) % (18446744073709551616 : Int)] : List Int)

end MakotoPkg
'
defs=$base
small="∀ (x0_src : List Int) (x0_dst : List Int),
  ((Makoto.Seq.len (MakotoPkg.m_words.sf_small (Makoto.Seq.update x0_src (1 : Int) (3 : Int)) (Makoto.Seq.update x0_dst (2 : Int) (4 : Int)))) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get (MakotoPkg.m_words.sf_small (Makoto.Seq.update x0_src (1 : Int) (3 : Int)) (Makoto.Seq.update x0_dst (2 : Int) (4 : Int))) w0)) ∧ ((Makoto.Seq.get (MakotoPkg.m_words.sf_small (Makoto.Seq.update x0_src (1 : Int) (3 : Int)) (Makoto.Seq.update x0_dst (2 : Int) (4 : Int))) w0) ≤ (4294967295 : Int)))))"
large="∀ (x0_src : List Int) (x0_dst : List Int),
  ((Makoto.Seq.len (MakotoPkg.m_words.sf_large (Makoto.Seq.update x0_src (1 : Int) (3 : Int)) (Makoto.Seq.update x0_dst (2 : Int) (4 : Int)))) = (8 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (8 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get (MakotoPkg.m_words.sf_large (Makoto.Seq.update x0_src (1 : Int) (3 : Int)) (Makoto.Seq.update x0_dst (2 : Int) (4 : Int))) w0)) ∧ ((Makoto.Seq.get (MakotoPkg.m_words.sf_large (Makoto.Seq.update x0_src (1 : Int) (3 : Int)) (Makoto.Seq.update x0_dst (2 : Int) (4 : Int))) w0) ≤ (18446744073709551615 : Int)))))"
claim 0 small "$small"
claim 0 large "$large"
mutate() {
    changed=$(printf '%s\n' "$2" | sed "$3")
    [ "$changed" != "$2" ] || exit 1
    claim 3 "$1" "$changed"
}
mutate length "$small" 's/(8 : Int)/(7 : Int)/'
mutate beyond "$large" 's/w0 < (8/w0 < (9/'
mutate lower "$small" 's/((0 : Int) ≤ (Makoto.Seq.get/((1 : Int) ≤ (Makoto.Seq.get/'
mutate upper "$large" 's/18446744073709551615/18446744073709551614/'
mutate narrowed "$small" 's/sf_small/sf_large/g'
mutate shifted "$small" 's/w0)/x0_src)/'
mutate absent "$large" 's/sf_large/sf_other/g'
mutate changed "$small" 's/sf_small/sf_large/'
mutate capture "$large" 's/(2 : Int)/w0/g'
mutate malformed "$small" 's/x0_src (1/x0_src, (1/g'
mutate extra "$large" 's/x0_src (1/x0_src) (x0_src (1/g'
bad_schema() {
    defs=$(printf '%s\n' "$base" | sed "$3")
    defs="$defs
"
    [ "$defs" != "$base" ] || exit 1
    claim 3 "$1" "$2"
    defs=$base
}
bad_schema type "$large" 's/x0_input : List Int/x0_input : Int/'
bad_schema alias "$small" 's/x0_other/x0_input/g'
bad_schema return "$small" 's/) : List Int :=/) : Int :=/'
bad_schema bound "$large" 's/18446744073709551616/18446744073709551617/'
bad_schema unbounded "$small" 's/ % (4294967296 : Int)//'
bad_schema zero "$large" 's/18446744073709551616/0/'
bad_schema offset "$small" 's/ % (4294967296 : Int)/ % (4294967296 : Int) + (1 : Int)/'
bad_schema hidden "$large" 's/x0_input (0/x0_input, (0/'
bad_schema short "$small" 's/, (Makoto.Seq.get x0_input (7 : Int)) % (4294967296 : Int)//'
bad_schema longer "$large" 's/] : List Int)/, (0 : Int)] : List Int)/'
bad_schema appended "$small" 's/] : List Int)/] : List Int) ++ x0_input/'
good=$(pin "$tmp/input")
printf 'a' >>"$tmp/input"
run "$tmp/input" "$good" 1 changed-archive
[ ! -s "$tmp/out" ]
echo 'Bounded list outputs controls passed.'
if [ "$#" = 2 ]; then
    here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
    "$2" "$here/norito-pinned/norito" "$here/norito.sources" archive > "$tmp/archive"
    run "$tmp/archive" 369020bd04554e58bf44619ab1c296ea7e2f7a523022c1aab4ba288cf403cf2c 3 pinned-norito
    tail -n 1 "$tmp/out"
    sed '$d' "$tmp/out" > "$tmp/open"
    [ "$(pin "$tmp/open")" = 3aabb02bb350eb528ee0ac39406c650711799629b00f0a763231d176f2cb6137 ]
    grep -q '^total 2804 .* elements 2 open 18$' "$tmp/out"
    echo 'Matched the ordered list of 18 open Norito statements.'
fi
