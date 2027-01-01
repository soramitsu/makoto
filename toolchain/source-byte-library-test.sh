#!/bin/sh
# Check the actual resolved implementation, all contracts and examples,
# and the proof module against an independent S0 identity archive. The
# linear search in std::bytes no longer needs proof methods 1271 to 1274.
# Keep the revision that does as a fixture, with all of its mutations.
set -eu
export LC_ALL=C
test "$#" = 2
derive=$1
driver=$2
fixture=$(CDPATH='' cd "$(dirname "$0")/maintainer/byte-library" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-byte-library.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
digest() {
    if command -v sha256sum >/dev/null 2>&1; then
        hash=$(sha256sum)
    else
        hash=$(shasum -a 256)
    fi
    printf '%s\n' "${hash%% *}"
}
reject() {
    expected=$1
    shift
    rc=0
    "$derive" "$@" > "$work/out" 2> "$work/err" || rc=$?
    if test "$rc" != "$expected" || test -s "$work/out"; then
        echo "Unexpected status or output for $1 ($rc)" >&2
        cat "$work/err" >&2
        exit 1
    fi
}

pkg=$work/pkg
mkdir -p "$pkg/src"
cat > "$pkg/Kamotsu.toml" <<'TOML'
[package]
name = "probe"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[capabilities]
io = true
fs = true
env = true
net = true
alloc = true
time = true
rand = true
thread = true
TOML
# Issue and replay every proof, then compare both locked builds.
establish() {
    dir=$1
    "$driver" lock "$dir" > "$work/lock"
    "$driver" locked "$dir" "$work/lock" > "$work/input"
    "$driver" source "$dir" | cmp - "$work/input"
    test "$(digest < "$work/input")" = "$source_hash"
    printf 'makoto-source-payload/2 %s sha256:%s sha256:%s %s\n' \
        "$(cut -d' ' -f2 "$work/lock")" "$source_hash" "$archive" "$count" > "$work/expected"
    "$derive" source-payload-candidate-v2 "$dir" > "$work/pin"
    cmp "$work/expected" "$work/pin"
    "$derive" issue-payload-v2 "$dir" "$work/pin" > "$work/wire"
    test "$(wc -l < "$work/wire")" -eq "$count"
    for method in $methods; do
        grep -q '"method":'"$method"'}' "$work/wire"
    done
    "$derive" source-payload-v2 "$dir" "$work/pin" "$work/wire" > "$work/result"
    grep -Fx "$count declared source payload proofs independently replayed." "$work/result" > /dev/null
    "$derive" evidence-lock-v1 payload-v2 "$work/pin" | cmp - "$work/lock"
    for mode in build build-checked; do
        "$derive" source-payload-v2 "$dir" "$work/pin" "$work/wire" "--$mode" > "$work/built.c"
        "$driver" "$mode-locked" "$dir" "$work/lock" > "$work/locked.c"
        test -s "$work/built.c"
        cmp "$work/locked.c" "$work/built.c"
        "${CC:-cc}" -std=c11 -O0 "$work/built.c" -o "$work/bin"
        "$work/bin"
    done
    reject 3 source-payload-candidate-v1 "$dir"
    reject 1 source-payload-v1 "$dir" "$work/pin" "$work/wire"
    damage '$d' '1p' 's|selection/2|selection/1|' 's/"method":1270/"method":1273/'
}
# Every edit must change the evidence, and every changed copy must fail.
damage() {
    for edit do
        sed "$edit" "$work/wire" > "$work/bad"
        if cmp -s "$work/wire" "$work/bad"; then exit 1; fi
        reject 1 source-payload-v2 "$dir" "$work/pin" "$work/bad"
    done
}
damage_loop() {
    damage 's/"method":1271/"method":01271/' 's/"method":1274/"method":1272/' \
        's/::find#s39[.]postcondition[.]3/::find#s39.postcondition.4/'
}
damage_examples() {
    damage 's/"method":1275/"method":1276/' 's/"method":1277/"method":01277/' \
        's/"method":1278/"method":1276/'
}

printf 'use std::bytes::append;\nfn main() {}\n' > "$pkg/src/main.mkt"
"$driver" lock "$pkg" > "$work/lock"
"$driver" locked "$pkg" "$work/lock" > "$work/input"
grep -Fx '#proof __std_bytes' "$work/input" > /dev/null
source_hash=$(digest < "$work/input")
case "$source_hash" in
    e977251263ae060360db7881305da820dd14188c1cfb7de5c8e10e5d0b44c659)
        count=341
        archive=829f100e135738db8cf12911dbb1e81d7da70bcfa5834584be7953dc87bd93c7
        ;;
    ecdd2efc51db92af90f940cae4f3efb86eebede5baa6acbe59a0ff4503b03e5a)
        count=403
        archive=4594e28ad9102a347cf5731eb017a9711c7cab9dee4e946ac3910678ca4c94b7
        ;;
    e2d9e32323f50fde8a5da8baf31070c4f4f9869b645a2a26104ccd6a839bc1e7)
        count=563
        archive=6c5d6d111e74f155f9d2125a82518672ac0edeee9abbb707ac90af23f954f8fe
        ;;
    *)
        echo "Unexpected std::bytes closure $source_hash" >&2
        exit 1
        ;;
esac
imported=$count
case $count in
    341) methods='1270 1271 1272 1273 1274' ;;
    403) methods='1270 1271 1272 1273 1274 1275 1276 1277 1278' ;;
    563) methods='1270 1275 1276 1277 1278' ;;
esac
establish "$pkg"
if test "$count" != 341; then damage_examples; fi
if test "$count" = 563; then
    # The range proved by the two halves of a search ends at the first match.
    damage 's/::scan#s26[.]postcondition[.]3/::scan#s26.postcondition.4/' \
        's/::probe#s14[.]precondition[.]3/::probe#s15.precondition.3/'
else
    damage_loop
fi

older=$work/older
mkdir -p "$older/src"
cp "$pkg/Kamotsu.toml" "$older/"
cp "$fixture/bytes.mkt" "$fixture/bytes.spec.mkt" "$fixture/bytes.proof.mkt" "$older/src/"
printf 'mod bytes;\nuse bytes::append;\nfn main() {}\n' > "$older/src/main.mkt"
source_hash=0335116fd32b0ce2218538a407e00f26f59e87bf684584bf19ba16044179db80
archive=9775e1b384f460a0a0fa1f46c202b2f28db500699b867edd973d0a75a567932f
count=403
methods='1270 1271 1272 1273 1274 1275 1276 1277 1278'
establish "$older"
damage_loop
damage_examples
echo "Matched the resolved std::bytes archive, $imported proofs and both locked builds."
echo "Matched the earlier std::bytes fixture, $count proofs and every damaged receipt."
