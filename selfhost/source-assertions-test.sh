#!/bin/sh
# Independent S0 exports cover every definition, ordered ID and claim.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
derive=$1
driver=$2
export LC_ALL=C
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-assertions-v19.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
candidate=source-model-candidate-v19
source=source-model-v19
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
    printf 'makoto-source-model/19 archive-coverage-v200 sha256:%s sha256:%s sha256:%s %s\n' "$1" "$2" "$2" "$3" > "$pin"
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
pkg=$work/assertions
mkdir -p "$pkg/src"
body=$pkg/src/view.mkt
spec=$pkg/src/view.spec.mkt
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
pub fn simple(input: usize) -> usize
    requires input < 64
    ensures result == input;

example simple(12) == 12;
example simple(1) != 2;
SOURCE
cat > "$pkg/src/view.mkt" <<'SOURCE'
pub fn simple(input: usize) -> usize {
    proof {
        assert input < 64;
        assert input <= 63;
    }
    input
}
SOURCE
reference 4b1076f7cd5d95afc3f5168823b72eaf514ba461406fe1958bf79f98d1544a3c \
    ae64a0c73df709a314153100c5faf1a1274b9e14bd0fa9d1fe8f1e3cd69d0979 9
accepted 9
check 1 source-model-candidate-v18 "$pkg" "$lock"
cp "$body" "$work/assert"
sed 's/assert input < 64;/assert input < 63;/' "$work/assert" > "$body"
check 1 "$source" "$pkg" "$pin"
reference dc3033022e60f53e263d28c89651b7901604138ce710a07635c0f7be2d32261d \
    d872c2a38e8f5dcbfb552defaaa3efc163b20bcdba6046faa03dc41b7145ee71 9
incomplete 'view::simple#s0.assert.1' 9
for edit in 's/assert input < 64;/assert input = 0;/' \
    's/assert input < 64;/assert missing < 64;/' \
    's/assert input < 64;/assert input[0] < 64;/' \
    's/assert input < 64;/assume input < 64;/' \
    's/assert input < 64;/assert input < 64/'; do
    sed "$edit" "$work/assert" > "$body"
    refused
done

cat > "$pkg/src/view.spec.mkt" <<'SOURCE'
#[derive(Copy)]
pub struct Pair {
    pub bytes: [u8; 2],
    pub flag: u8,
}

spec fn two(entries: Seq<u8>) -> bool {
    entries.len() == 2
}

pub fn identity(pair: Pair) -> Pair
    ensures two(result.bytes@);

example identity(Pair { bytes: [1, 2], flag: 3 }) == Pair { bytes: [1, 2], flag: 3 };
example identity(Pair { bytes: [0, 0], flag: 3 }) == Pair { bytes: [0, 0], flag: 3 };
SOURCE
cat > "$pkg/src/view.mkt" <<'SOURCE'
pub fn identity(pair: Pair) -> Pair {
    pair
}
SOURCE
reference 912cb116b61623d305b574b86808538da9d998a69d1e21d19a643c6fb5ccb6a8 \
    2bd270994c3f85e1b17114f0dda5fbc41fcfcda8b906d72307e1ef6e8057bac0 5
accepted 5
check 1 source-model-candidate-v18 "$pkg" "$lock"
cp "$spec" "$work/pair"
for edit in 's/result.bytes@/result.flag@/' 's/result.bytes@/result.absent@/' \
    's/result.bytes@/result.bytes[0]@/' 's/pub bytes: \[u8; 2\]/pub bytes: [u16; 2]/'; do
    sed "$edit" "$work/pair" > "$spec"
    refused
done
sed 's/ensures two/ensures !two/' "$work/pair" > "$spec"
reference 7959264e8e5eacce26dfd32ff30a9d6dbe8377abcf440397d45b0f9e3cb415ab \
    ffa4b1bd8bc32078230d4ab90c247757dccd2b635dfeb6ccb6edebc7eb395226 5
incomplete 'view::identity#s0.postcondition.1' 5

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
modules = ["view", "predicate"]
SOURCE
cat > "$pkg/src/predicate.spec.mkt" <<'SOURCE'
pub spec fn allowed(i: usize) -> bool {
    i < 64
}
SOURCE
cat > "$pkg/src/predicate.mkt" <<'SOURCE'
// Declarations only.
SOURCE
cat > "$pkg/src/view.spec.mkt" <<'SOURCE'
use predicate::allowed;

spec fn small(i: usize) -> bool {
    allowed(i)
}

pub fn simple(input: usize) -> usize
    requires allowed(input)
    ensures allowed(result);

example simple(12) == 12;
example simple(1) == 1;
SOURCE
cat > "$pkg/src/view.mkt" <<'SOURCE'
pub fn simple(input: usize) -> usize {
    input
}
SOURCE
reference 5e27db8f662bdfbbeebf56a105a48c28cfc46d1281dc67c92db06bb743d98eb8 \
    fc3bac12d3b84ffa367a1775ee627b7738508350b7747e3c20684da5070712db 7
accepted 7
check 1 source-model-candidate-v18 "$pkg" "$lock"
cp "$spec" "$work/public"
cp "$pkg/src/predicate.spec.mkt" "$work/definition"
sed 's/pub spec fn/spec fn/' "$work/definition" > "$pkg/src/predicate.spec.mkt"
refused
cp "$work/definition" "$pkg/src/predicate.spec.mkt"
sed '1a\
use predicate::allowed;
' "$work/public" > "$spec"
refused
sed '1a\
spec fn allowed(i: usize) -> bool { false }
' "$work/public" > "$spec"
refused
for edit in 's/use predicate/use absent/' 's/use predicate/use view/' \
    's/::allowed;/::ok as allowed;/' 's/    allowed(i)/    absent::allowed(i)/';do
    sed "$edit" "$work/public" > "$spec"
    refused
done
cp "$work/public" "$spec"
sed 's/    input$/    64/' "$body" > "$work/false"
cp "$work/false" "$body"
reference 5a42d1552818fcbf28ea93b71a8efd0aab3a5b5d9d7d325af19259d269adfda6 \
    0b6a724a4366e3694269530b4b58c44e3d18e121149f7f1c3bbe0093b3fa6a03 7
incomplete 'view::simple#s0.postcondition.1' 7
echo "Block assertions, result views and imported specifications passed."
