#!/bin/sh
# Check the actual resolved implementation, all contracts and examples,
# and the proof module against an independent S0 identity archive.
set -eu
export LC_ALL=C
test "$#" = 2
derive=$1
driver=$2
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
printf 'use std::bytes::append;\nfn main() {}\n' > "$pkg/src/main.mkt"
"$driver" lock "$pkg" > "$work/lock"
"$driver" locked "$pkg" "$work/lock" > "$work/input"
"$driver" source "$pkg" | cmp - "$work/input"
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
    *)
        echo "Unexpected std::bytes closure $source_hash" >&2
        exit 1
        ;;
esac
printf 'makoto-source-payload/2 %s sha256:%s sha256:%s %s\n' \
    "$(cut -d' ' -f2 "$work/lock")" "$source_hash" "$archive" "$count" > "$work/expected"
"$derive" source-payload-candidate-v2 "$pkg" > "$work/pin"
cmp "$work/expected" "$work/pin"
"$derive" issue-payload-v2 "$pkg" "$work/pin" > "$work/wire"
test "$(wc -l < "$work/wire")" -eq "$count"
for method in 1270 1271 1272 1273 1274; do
    grep -q '"method":'"$method"'}' "$work/wire"
done
if test "$count" = 403; then
    for method in 1275 1276 1277 1278; do
        grep -q '"method":'"$method"'}' "$work/wire"
    done
fi
"$derive" source-payload-v2 "$pkg" "$work/pin" "$work/wire" > "$work/result"
grep -Fx "$count declared source payload proofs independently replayed." "$work/result" > /dev/null
"$derive" evidence-lock-v1 payload-v2 "$work/pin" | cmp - "$work/lock"
for mode in build build-checked; do
    "$derive" source-payload-v2 "$pkg" "$work/pin" "$work/wire" "--$mode" > "$work/built.c"
    "$driver" "$mode-locked" "$pkg" "$work/lock" > "$work/locked.c"
    test -s "$work/built.c"
    cmp "$work/locked.c" "$work/built.c"
    "${CC:-cc}" -std=c11 -O0 "$work/built.c" -o "$work/bin"
    "$work/bin"
done
reject 3 source-payload-candidate-v1 "$pkg"
reject 1 source-payload-v1 "$pkg" "$work/pin" "$work/wire"
for edit in '$d' '1p' 's|selection/2|selection/1|' 's/"method":1270/"method":1273/' \
    's/"method":1271/"method":01271/' 's/"method":1274/"method":1272/' \
    's/::find#s39[.]postcondition[.]3/::find#s39.postcondition.4/'; do
    sed "$edit" "$work/wire" > "$work/bad"
    if cmp -s "$work/wire" "$work/bad"; then exit 1; fi
    reject 1 source-payload-v2 "$pkg" "$work/pin" "$work/bad"
done
if test "$count" = 403; then
    for edit in 's/"method":1275/"method":1276/' 's/"method":1277/"method":01277/' \
        's/"method":1278/"method":1276/'; do
        sed "$edit" "$work/wire" > "$work/bad"
        if cmp -s "$work/wire" "$work/bad"; then exit 1; fi
        reject 1 source-payload-v2 "$pkg" "$work/pin" "$work/bad"
    done
fi
echo "Matched the resolved std::bytes archive, $count proofs and both locked builds."
