#!/bin/sh
# Independent S0 exports cover every definition, ordered ID and claim.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
derive=$1
driver=$2
export LC_ALL=C
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-exits-v27.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
candidate=source-model-candidate-v27
source=source-model-v27
lock=$work/lock
pin=$work/pin
check() {
    expected=$1
    shift
    rc=0
    "$derive" "$@" > "$work/out" 2> "$work/err" || rc=$?
    if [ "$rc" != "$expected" ]; then
        cat "$work/out" "$work/err" >&2
        echo "Expected $expected, got $rc for $*" >&2
        exit 1
    fi
    if [ "$rc" = 1 ] || [ "$rc" = 2 ] || { [ "$rc" = 3 ] && [ "$1" = "$candidate" ]; }; then
        test ! -s "$work/out"
    fi
}
reference() {
    printf 'makoto-source-model/27 archive-coverage-v216 sha256:%s sha256:%s sha256:%s %s\n' "$1" "$2" "$2" "$3" > "$pin"
}
incomplete() {
    "$driver" lock "$pkg" > "$lock"
    check 3 "$candidate" "$pkg" "$lock"
    grep -Fxq "open $1" "$work/err"
    check 3 "$source" "$pkg" "$pin"
    grep -Fxq "open $1" "$work/out"
    grep -q "^total $2 .* open [1-9]" "$work/out"
}
accepted() {
    "$driver" lock "$pkg" > "$lock"
    check 0 "$candidate" "$pkg" "$lock"
    cmp "$pin" "$work/out"
    check 0 "$source" "$pkg" "$pin"
    grep -q "^total $1 .* open 0$" "$work/out"
}
refused() {
    "$driver" lock "$pkg" > "$work/changed"
    check 1 "$candidate" "$pkg" "$work/changed"
}
pkg=$work/exits
mkdir -p "$pkg/src"
body=$pkg/src/view.mkt
cat > "$pkg/Kamotsu.toml" <<'SOURCE'
[package]
name = "view"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[verification]
memory_safety = "required"
arithmetic_safety = "required"
functional_correctness = "required"
concurrency_safety = "required"
verified_dependencies = true
verified_codegen = false
allow_unproven_assumptions = false

[library]
modules = ["view"]
SOURCE
cat > "$pkg/src/view.spec.mkt" <<'SOURCE'
pub fn first(data: &[u8]) -> usize
    ensures result <= data.len();

example first([]) == 0;
example first([0, 1]) != 3;
SOURCE
cat > "$pkg/src/view.mkt" <<'SOURCE'
pub fn first(data: &[u8]) -> usize {
    let mut i: usize = 0;
    while i < data.len()
        invariant i <= data.len()
        decreases data.len() - i
    {
        if data[i] == 0 {
            i += 1;
            continue;
        }
        if data[i] == 1 {
            break;
        }
        i += 1;
    }
    i
}
SOURCE
reference 5e20eb88fe396f93890bbd39228453740d14fca9d8d5d3eb8be073c4017060c9 \
    736fb3f670934dadbab1233aeb41f6b783c34e5b1c7079433c2e1c7b467a9475 14
accepted 14
check 1 source-model-candidate-v26 "$pkg" "$lock"
cp "$body" "$work/base"
sed 's@makoto-source-model/27@makoto-source-model/26@' "$pin" > "$work/wrong-profile"
check 1 "$source" "$pkg" "$work/wrong-profile"
for edit in 's/continue;/break;/' \
    's/break;/break outside;/' \
    's/break;/break; i += 1;/' \
    's/continue;/continue 1;/' \
    's/continue;/continue; i += 1;/' \
    's/decreases data.len() - i//' \
    's/let mut i: usize = 0;/let mut i: usize = 0; break;/'; do
    sed "$edit" "$work/base" > "$body"
    refused
done
# Every explicit continue must re-establish each invariant and
# decrease the original measure at the continue site.
sed 's/            i += 1;/            i += 0;/' "$work/base" > "$body"
check 1 "$source" "$pkg" "$pin"
reference 91742d411868b60c5b25db7000620e6a0d7cc3d8061b4053dbf45bbef5cb8a2d \
    d90ae53046cfec6906d560d5a4650d4d01075ab77e5bd4ae2b5b903f77be2d26 14
incomplete 'view::first#s11.termination.1' 14
sed 's/            i += 1;/            i += 2;/' "$work/base" > "$body"
reference 7f60f36e28359d3d5d6fc27a9a5c83dd1bcc0fdc28a34009bbfa63ee9f8137ad \
    091faf47098239603c74165a53df946e3929ffaade8ba90e6e22231cd2667cb6 14
incomplete 'view::first#s11.invariant_preserved.1' 14
# An early exit can carry a different local value than the false
# guard. A postcondition on that value must hold on both exits.
sed 's/            break;/            i += 1; break;/' "$work/base" > "$body"
reference 8237fc67cdc65d7ae7b81c30b593827b0458bbede3043e784f83667f051b34dc \
    3e673c55367cd6957e2e94a404a9db660ecf1cc11605ddf2611f6e1b384e4041 15
accepted 15
sed 's/            break;/            i += 2; break;/' "$work/base" > "$body"
reference d776a739eb0f3a2819af17589e7f6de2f240de6d21e7285cfadf7d068968421c \
    c2efa4c9311b3a306121b5eb474ea41d1fda9265a459c7173c9a5d0d98cd5230 15
incomplete 'view::first#s23.postcondition.1' 15
# Nested exits use the nearest loop's selector. The outer continue
# keeps the original measure and the outer break remains available.
cat > "$pkg/src/view.mkt" <<'SOURCE'
pub fn first(data: &[u8]) -> usize {
    let mut i: usize = 0;
    while i < data.len()
        invariant i <= data.len()
        decreases data.len() - i
    {
        let mut n: usize = 2;
        while n > 0
            invariant n <= 2
            decreases n
        {
            if n == 1 { break; }
            n -= 1;
        }
        if data[i] == 0 {
            i += 1;
            continue;
        }
        if data[i] == 1 {
            break;
        }
        i += 1;
    }
    i
}
SOURCE
reference 4d100939e51897015fb910589a9065c23fa53c5390d6e504ac48956c870434c7 \
    32f8d873455397f351fd0fcb67476ca7f1a083b7310192741d444a488fbfd5bf 18
accepted 18
echo 'Loop exit checks passed.'
