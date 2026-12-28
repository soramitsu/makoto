#!/bin/sh
# Independently specify small examples and their exact claims. Every mutation
# rebuilds the source tree and outer digests so it reaches the inner checks.
set -eu
program=${1:?path to makoto-examples}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-examples.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C
pkg=$tmp/pkg
mkdir -p "$pkg/src" "$tmp/objects"
printf 'mod z;\nfn main() {}\n' > "$pkg/src/main.mkt"
printf 'pub fn tiny(x: u8) -> bool { return x == 5; }\n' > "$pkg/src/z.mkt"
printf '[package]\nname = "fixture"\n' > "$pkg/Kamotsu.toml"
printf 'ABC' > "$tmp/artifact"
hash() {
    { printf 'makoto.%s.v1\000' "$1"; cat; } > "$tmp/input"
    if command -v sha256sum >/dev/null 2>&1; then
        sum=$(sha256sum < "$tmp/input")
    else
        sum=$(shasum -a 256 < "$tmp/input")
    fi
    printf '%s' "${sum%% *}"
}
artifact=$(hash artifact < "$tmp/artifact")
defs=sha256:6ad32853a39239ba8faed87316232c3af2752e61b3981298d8bea8812167148f
prelude=sha256:e34334bf6cb7d4c13ab776306208f1026b99f853817a715413b9595721a603cf
build=sha256:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
goal() {
    printf '{"definitions":"%s","prelude":"%s","rules":2,"statement":"%s"}' "$defs" "$prelude" "$1" | hash goal
}
record() {
    printf '{"digest":"sha256:%s","path":"%s","role":"%s"}' "$(hash source < "$pkg/$1")" "$1" "$2"
}
item() {
    printf '{"base":"sha256:%s","goal":"sha256:%s","id":"%s","profile":"makoto-linear/4","translation":"contextual","weights":[[1]]}' "$base" "$2" "$1" > "$tmp/obj"
    key=$(hash evidence < "$tmp/obj")
    cp "$tmp/obj" "$tmp/objects/$key"
    printf '{"axioms":[],"class":"%s","depends_on":[],"evidence":"sha256:%s","goal":"sha256:%s","id":"%s","span":"src/z.spec.mkt:1:1","status":"proved"}' "$3" "$key" "$2" "$1"
}
signature='pub fn tiny(x: u8) -> bool ensures result == (x == 5);'
call='example tiny(5) '
domain='((0 : Int) ≤ (5 : Int)) ∧ ((5 : Int) ≤ (255 : Int))'
third=
fixture() {
    label=$1
    want=$2
    result=$3
    printf '%s\n%s%s;\n' "$signature" "$call" "$result" > "$pkg/src/z.spec.mkt"
    files="[$(record Kamotsu.toml manifest),$(record src/main.mkt module),$(record src/z.mkt module),$(record src/z.spec.mkt spec)]"
    tree=$(printf '%s' "$files" | hash source-tree)
    a='z::@example1#d.example.1'
    b=${5:-'z::@example1#d.example.2'}
    x=$(goal "$domain")
    y=$(goal "$4")
    total=2
    tail=
    if [ -n "$third" ]; then
        total=3
        c='z::@example1#d.example.3'
        z=$(goal "$third")
        tail=$(printf ',["%s","sha256:%s"]' "$c" "$z")
    fi
    base=$(printf '{"definitions":"%s","goals":[["%s","sha256:%s"],["%s","sha256:%s"]%s],"kernel":"%s","prelude":"%s","support":[]}' "$defs" "$a" "$x" "$b" "$y" "$tail" "$build" "$prelude" | hash base)
    {
        printf '{"artifact":{"digest":"sha256:%s","name":"fixture","size":3},"assumptions":[],"base":"sha256:%s","definitions":"%s","obligations":[' "$artifact" "$base" "$defs"
        item "$a" "$x" example
        printf ','
        item "$b" "$y" "${6:-example}"
        if [ -n "$third" ]; then
            printf ','
            item "$c" "$z" example
        fi
        printf '],"ofuda":1,"package_policy":{"verdict":"pass"},"sources":{"files":%s,"tree":"sha256:%s"},' "$files" "$tree"
        printf '"summary":{"assumed":0,"open":0,"proved":%s,"total":%s},"toolchain":{"build":"%s","kernel":{"build":"%s","name":"makoto-linear","version":"4"},"makoto":"0.2.0","portfolio":"linear-elimination/4","prelude":"%s","saniwa_profile":"makoto-linear/4","ukehi_rules":2}}' "$total" "$total" "$build" "$build" "$prelude"
    } > "$tmp/ofuda"
    pin=$(hash ofuda < "$tmp/ofuda")
    rc=0
    "$program" "$tmp/ofuda" "$pin" "$tmp/artifact" "$tmp/objects" "$pkg" > "$tmp/out" 2>"$tmp/diag" || rc=$?
    if [ "$rc" != "$want" ]; then
        echo "Unexpected example check result for $label" >&2
        cat "$tmp/diag" >&2
        exit 1
    fi
    if [ "$want" = 0 ]; then
        grep -q "^$total companion example statements" "$tmp/out"
    else
        [ ! -s "$tmp/out" ]
    fi
}
yes='(true = true) ↔ ((5 : Int) = (5 : Int))'
no='(false = true) ↔ ((5 : Int) = (5 : Int))'
fixture admitted 0 'admits true' "$yes"
fixture forbidden 0 'forbids false' "¬($no)"
fixture rebound-false 1 'admits false' "$no"
fixture rebound-negation 1 'forbids true' "¬($yes)"
fixture different-source 1 'admits false' "$yes"
fixture unrelated-true 1 'admits true' 'True'
fixture wrong-id 1 'admits true' "$yes" 'z::@example2#d.example.2'
fixture wrong-class 1 'admits true' "$yes" 'z::@example1#d.example.2' postcondition

# Same-module private examples have identical statements. A second
# declaration with a different visibility must still be ambiguous.
printf 'fn tiny(x: u8) -> bool { return x == 5; }\n' > "$pkg/src/z.mkt"
signature='fn tiny(x: u8) -> bool ensures result == (x == 5);'
fixture private-admitted 0 'admits true' "$yes"
fixture private-forbidden 0 'forbids false' "¬($no)"
fixture private-false 1 'admits false' "$no"
signature="pub $signature $signature"
fixture ambiguous 1 'admits true' "$yes"
signature='pub tiny(x: u8) -> bool ensures result == (x == 5);'
fixture missing-fn 1 'admits true' "$yes"

# A unit example with an explicit precondition gets a third goal.
printf 'pub fn tiny(x: u8) {}\n' > "$pkg/src/z.mkt"
call=
signature='pub fn tiny(x: u8) requires x < 0x6;'
third=True
fixture requirement 0 'example tiny(5)' '(5 : Int) < (6 : Int)'
signature='pub fn tiny(x: u8) requires x < 5;'
fixture false-requirement 1 'example tiny(5)' '(5 : Int) < (5 : Int)'
third=
fixture omitted-claim 1 'example tiny(5)' 'True'

# The domain must include distinct initial and final vector literals.
printf 'pub fn tiny(v: &mut Vec<u8>) -> bool uses alloc { return false; }\n' > "$pkg/src/z.mkt"
signature='pub fn tiny(v: &mut Vec<u8>) -> bool uses alloc ensures result ==> old(v).len() < v.len();'
initial='({ elems := ([] : List Int), cap := (0 : Int) } : Makoto.V2.Vec Int)'
final='({ elems := ([(7 : Int)] : List Int), cap := (1 : Int) } : Makoto.V2.Vec Int)'
vector_domain() {
    xs="($1.elems)"
    length="(Makoto.Seq.len $xs)"
    cap="(Makoto.V2.cap $1)"
    printf '%s' "($length ≤ $cap) ∧ (($cap ≤ (18446744073709551615 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < $length) → (((0 : Int) ≤ (Makoto.Seq.get $xs w0)) ∧ ((Makoto.Seq.get $xs w0) ≤ (255 : Int))))))"
}
old_len="(Makoto.Seq.len ($initial.elems))"
new_len="(Makoto.Seq.len ($final.elems))"
domain="($(vector_domain "$initial")) ∧ ($(vector_domain "$final"))"
vector="(true = true) → ($old_len < $new_len)"
fixture vector-growth 0 'example tiny([] => [7]) admits true' "$vector"
fixture different-output 1 'example tiny([] => [8]) admits true' "$vector"
fixture missing-output 1 'example tiny([]) admits true' "$vector"
fixture switched-projections 1 'example tiny([] => [7]) admits true' "(true = true) → ($new_len < $old_len)"
domain="($(vector_domain "$final")) ∧ ($(vector_domain "$initial"))"
fixture false-vector 1 'example tiny([7] => []) admits true' "(true = true) → ($new_len < $old_len)"
echo 'Source example regeneration passed with six positive cases and fifteen refusals.'
