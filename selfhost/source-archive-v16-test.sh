#!/bin/sh
# Independent S0 exports cover every definition, ordered ID and claim.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
derive=$1
driver=$2
export LC_ALL=C
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-archive-v16.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
candidate=source-archive-candidate-v16
source=source-archive-v16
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
    printf 'makoto-source-archive/16 archive-coverage-v169 sha256:%s sha256:%s %s\n' "$1" "$2" "$3" > "$pin"
}
incomplete() {
    "$driver" lock "$pkg" > "$lock"
    check 3 "$candidate" "$pkg" "$lock"
    grep -Fxq "open $1" "$work/err"
    check 3 "$source" "$pkg" "$pin"
    grep -Fxq "open $1" "$work/out"
    grep -q "^total $2 .* open [1-9]" "$work/out"
}
pkg=$work/guards
mkdir -p "$pkg/src"
cat > "$pkg/Kamotsu.toml" <<'SOURCE'
[package]
name = "archive_guards"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.1.0"

[library]
modules = ["sample"]
SOURCE
cat > "$pkg/src/sample.mkt" <<'SOURCE'
pub fn measured(data: &[u8]) -> Option<usize> {
    let length = Some(data.len());
    length
}
SOURCE
cat > "$pkg/src/sample.spec.mkt" <<'SOURCE'
spec fn down(n: int) -> int
    requires 0 <= n
    requires n <= 10
    decreases n
{
    if n > 0 { down(n - 1) } else { 0 }
}

spec fn bounded(n: int) -> int
    requires 0 <= n && n <= 10
{
    down(n)
}

pub fn measured(data: &[u8]) -> Option<usize>
    ensures match result { Some(n) => n == data.len(), None => false, };
SOURCE
reference 241fa9b22e22eeb6ff2511c04f7bd79cd3bda31f2e99398de8994a9f3b37c0b1 \
    42d209d5798aa097baec12433148881e7f517540b714344e6f989e33b28b5540 6
"$driver" lock "$pkg" > "$lock"
check 0 "$candidate" "$pkg" "$lock"
cmp "$pin" "$work/out"
check 0 "$source" "$pkg" "$pin"
grep -q '^total 6 .* open 0$' "$work/out"
check 1 source-archive-candidate-v15 "$pkg" "$lock"
check 2 "$candidate" "$pkg" "$lock" --build
check 1 "$source" "$pkg" "$lock"
spec=$pkg/src/sample.spec.mkt
body=$pkg/src/sample.mkt
cp "$spec" "$work/spec"
cp "$body" "$work/body"
# No inferred payload for None. Recursive domains are limited to two clauses.
sed 's/Some(data.len())/None/' "$work/body" > "$body"
"$driver" lock "$pkg" > "$work/changed"
check 1 "$candidate" "$pkg" "$work/changed"
mv "$work/body" "$body"
sed '/requires n <= 10/a\
    requires n >= 0
' "$work/spec" > "$spec"
"$driver" lock "$pkg" > "$work/changed"
check 1 "$candidate" "$pkg" "$work/changed"
# Preserve the false assertion and the caller's second precondition.
sed 's/n == data.len()/n != data.len()/' "$work/spec" > "$spec"
check 1 "$candidate" "$pkg" "$lock"
check 1 "$source" "$pkg" "$pin"
reference f83452d13f528e5bbe89b0859bdddc8373537aea6bdbe5452f2bdea4de78c792 \
    447237dbe4ff1cfee438716ab718f7243c9b34d859e36f7bd26901c2e5641194 6
incomplete 'sample::measured#s2.postcondition.1' 6
sed 's/requires n <= 10/requires n <= 9/' "$work/spec" > "$spec"
reference 6bfde10573ca9992303c94136669691d0b41d3c1bad8ed92349fc1143a5e2d4c \
    7c3c1279dbd5d523a3c292e334cb6b0ba372f5c7b319723212bbbffa5fe1b8e3 6
incomplete 'sample::bounded#d.spec_wf.2' 6

# The Some binder belongs only to its arm and the joined implications.
pkg=$work/option
mkdir -p "$pkg/src"
sed 's/archive_guards/option_arms/' "$work/guards/Kamotsu.toml" > "$pkg/Kamotsu.toml"
cat > "$pkg/src/sample.mkt" <<'SOURCE'
pub fn size(scratch: &mut [usize]) -> usize {
    scratch.len()
}
SOURCE
cat > "$pkg/src/sample.spec.mkt" <<'SOURCE'
pub const LIMIT: usize = 8;
pub fn size(scratch: &mut [usize]) -> usize
    requires scratch.len() <= LIMIT
    ensures result == scratch.len();
SOURCE
cat > "$pkg/src/sample.proof.mkt" <<'SOURCE'
lemma all_cases(r: Option<usize>, m: usize)
    ensures 0 <= m
{
    match r {
        Some(k) => {
            if k < m { assert k < m; }
            else if k > m { assert k > m; }
        },
        None => { assert m >= 0; },
    }
}
SOURCE
reference 309696c33aef6c19b272e77242d482ab522aeded9de778da87f4474c6f6e2c98 \
    8b5b6a2827574e9c0ce7c2f109778c284bcb02b4116d8b8bcb2f2aa34348d374 5
"$driver" lock "$pkg" > "$lock"
check 0 "$candidate" "$pkg" "$lock"
cmp "$pin" "$work/out"
check 0 "$source" "$pkg" "$pin"
grep -q '^total 5 .* open 0$' "$work/out"
check 1 source-archive-candidate-v15 "$pkg" "$lock"
lemmas=$pkg/src/sample.proof.mkt
cp "$lemmas" "$work/lemmas"
sed '/None =>/d' "$work/lemmas" > "$lemmas"
"$driver" lock "$pkg" > "$work/changed"
check 1 "$candidate" "$pkg" "$work/changed"
sed 's/Some(k)/Some(m)/;s/k </m </g;s/k >/m >/g' "$work/lemmas" > "$lemmas"
"$driver" lock "$pkg" > "$work/changed"
check 1 "$candidate" "$pkg" "$work/changed"
sed 's/assert k > m;/assert k < m;/' "$work/lemmas" > "$lemmas"
reference 4034d818b562529bf70fbb23588d0d5b9bfca2e14d9c38967ca2082fe4ff146d \
    1ff09ec899f9d67c1c0c730684e422ed52f1483589fa043c976a1c8474edde7a 5
incomplete 'sample::all_cases#s4.assert.1' 5
sed 's/assert m >= 0;/assert false;/' "$work/lemmas" > "$lemmas"
reference 12a5b4eb8bd84b7c1ada2ef55e530b3c715c7a4520fc07ea98a04cc2c326b834 \
    ebee4cd20ff8a50b3d3bc51e86c2c37d5a011aef62d5b00d6ba5b64e573e06a0 5
incomplete 'sample::all_cases#s5.assert.1' 5
echo 'Matched recursive assumptions and option branches. Four false source edits stayed open.'
