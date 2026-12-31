#!/bin/sh
# Independent S0 exports cover every definition, ordered ID and claim.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
derive=$1
driver=$2
export LC_ALL=C
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-metrics-v26.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
candidate=source-model-candidate-v26
source=source-model-v26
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
    printf 'makoto-source-model/26 archive-coverage-v214 sha256:%s sha256:%s sha256:%s %s\n' "$1" "$2" "$2" "$3" > "$pin"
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
pkg=$work/metrics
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
#[derive(Copy)]
pub struct Limit {
    pub bound: usize,
}

pub fn height(n: usize) -> usize
    ensures result == n;

example height(3) == 3;
example height(0) != 1;
SOURCE
cat > "$pkg/src/view.mkt" <<'SOURCE'
fn climb(lim: Limit, depth: usize) -> usize
    requires depth <= lim.bound
    ensures result == lim.bound
    decreases lim.bound - depth
{
    if depth >= lim.bound { return depth; }
    climb(lim, depth + 1)
}

pub fn height(n: usize) -> usize {
    let lim: Limit = Limit { bound: n };
    climb(lim, 0)
}
SOURCE
reference 5b8de73c030fef17d871f66fb3cecf93e8cb543124e0a7cdfe0b25c80f7ce6d6 \
    6105da813a095bde582e34d7afb553a3e21aacf227f554ebdd72bde0bec67f0f 11
accepted 11
check 1 source-model-candidate-v25 "$pkg" "$lock"
cp "$body" "$work/rise"
sed 's@makoto-source-model/26@makoto-source-model/25@' "$pin" > "$work/wrong-profile"
check 1 "$source" "$pkg" "$work/wrong-profile"
cp "$pkg/src/view.spec.mkt" "$work/decl"
sed 's/pub bound: usize,/pub bound: usize, pub bound: usize,/' "$work/decl" > "$pkg/src/view.spec.mkt"
refused
cp "$work/decl" "$pkg/src/view.spec.mkt"
# Explicit casts keep this program well-typed, but the measure has
# a u64 subtrahend outside this profile's usize-only grammar.
sed -e 's/depth: usize/depth: u64/' \
    -e 's/depth >= lim.bound/depth >= (lim.bound as u64)/' \
    -e 's/return depth;/return depth as usize;/' "$work/rise" > "$body"
refused
for edit in 's/decreases lim.bound/decreases lim.missing/' \
    's/decreases lim.bound/decreases unit.bound/' \
    's/decreases lim.bound/decreases depth.bound/' \
    's/decreases lim.bound/decreases lim.bound.x/' \
    's/lim: Limit, depth: usize/lim: Limit, depth: usize, depth: usize/' \
    's/decreases lim.bound - depth/decreases lim.bound - other/;s/    if depth/    let other: usize = depth; if depth/' \
    's/decreases lim.bound - depth/decreases lim.bound - depth - 1/' \
    's/decreases lim.bound - depth/decreases depth - lim.bound/'; do
    sed "$edit" "$work/rise" > "$body"
    refused
done
sed 's/climb(lim, depth + 1)/climb(lim, depth)/' "$work/rise" > "$body"
check 1 "$source" "$pkg" "$pin"
reference 3bb57050b83659e37c3767b9fe8b687fb7c561de1d0c24b9c6bb5c2374abd81a \
    57153ddeb679d0ba2339b620cfbc0b5d24763cdffe2d8147ff5f70128a1d2fb6 10
incomplete 'view::climb#s4.termination.1' 10
sed 's/climb(lim, depth + 1)/climb(lim, depth + 2)/' "$work/rise" > "$body"
reference afe21ae04cb93e1ddb04acc38fb8ffd2cef07565535dd88c5282278d30cf00c7 \
    c3f614adfc82738f2877c8048e1af23231a8406491a38a2c68bfb8663c917c78 11
incomplete 'view::climb#s5.precondition.1' 11
grep -Fxq 'open view::climb#s4.overflow.1' "$work/out"
sed 's/return depth;/return 0;/' "$work/rise" > "$body"
reference f7dec1700353e4e8f17caa5702466b5d4275c93b1dbe38d5a34caf5c07824dcc \
    1c561aee53a035200ae3421206d4ffdaced5a2ec232f626f20c3946c74f82034 11
incomplete 'view::climb#s3.postcondition.1' 11

# A recursive call that replaces the record must project the field
# of the actual argument, while the entry measure still uses lim.
cat > "$pkg/src/view.spec.mkt" <<'SOURCE'
#[derive(Copy)]
pub struct Limit {
    pub bound: usize,
}

pub fn height(n: usize) -> usize
    ensures result == 0;

example height(3) == 0;
example height(0) != 1;
SOURCE
cat > "$pkg/src/view.mkt" <<'SOURCE'
fn climb(lim: Limit, depth: usize) -> usize
    requires depth <= lim.bound
    ensures result == depth
    decreases lim.bound - depth
{
    if depth >= lim.bound { return depth; }
    let child: Limit = Limit { bound: lim.bound - 1 };
    climb(child, depth)
}

pub fn height(n: usize) -> usize {
    let lim: Limit = Limit { bound: n };
    climb(lim, 0)
}
SOURCE
reference ff24c5807eb7ce00b2a0d8a2943897d11fc20b4022d942d5d7b5860fbc1bcf46 \
    98d221def82398469bdd95046b965da22b25ed79010f4bdcd60003612c13780d 11
accepted 11
sed 's/lim.bound - 1/lim.bound/' "$body" > "$work/stalled"
cp "$work/stalled" "$body"
reference f0db892bf5b678399bb2cff06d4d717dc305b72b8c084a833f0678a8059619fb \
    b3abca63f60e7c3157bf73ff66076111c6918d39cf5d8e2eba163dfac18b9cb0 10
incomplete 'view::climb#s6.termination.1' 10
echo 'Record field termination checks passed.'
