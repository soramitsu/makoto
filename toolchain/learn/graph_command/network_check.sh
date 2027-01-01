#!/bin/sh
# Run drawn networks as programs on graphs of many shapes.
#   network_check.sh COMPILER FRONT CORE_RUN [PROGRAM]
# FRONT is the focused emitter from toolchain/front/check.sh (makotoc).
# These assertions run in CORE_RUN. The packaged compiler would also
# require a static proof of each test assertion before emitting Core. Each
# network becomes a package with both forms of its body. Its tests compare
# them with the prediction of the training library, and with the answer of the
# teacher for graphs that the network leaves to it.
set -eu
if [ "$#" != 3 ] && [ "$#" != 4 ]; then echo "usage: network_check.sh COMPILER FRONT CORE_RUN [PROGRAM]" >&2; exit 2; fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
front=$2
runner=$3
tmp=$(mktemp -d "${TMPDIR:-/tmp}/graph-networks.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C
program=${4:-$tmp/network}
[ "$#" = 4 ] || sh "$here/network_build.sh" "$1" "$program"
count=$("$program")
[ "$count" = 25 ] || { echo "expected 25 networks, found $count" >&2; exit 1; }
mkdir -p "$tmp/package/src" "$tmp/std"
cp "$root/std/intrinsics.spec.mkt" "$tmp/std/"
cat > "$tmp/package/Kamotsu.toml" <<END
[package]
name = "networks"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.1.0"
proof_profile = "makoto-linear/3"

[library]
modules = ["networks"]
END
run() {
    "$front" emit-core --std "$tmp/std" "$tmp/package" > "$tmp/core" 2> "$tmp/out" || return 1
    "$runner" test "$tmp/core" > "$tmp/out" 2>&1
}
i=0
tests=0
while [ "$i" -lt "$count" ]; do
    "$program" "$i" > "$tmp/package/src/networks.mkt"
    written=$(grep -c '^#\[test\]$' "$tmp/package/src/networks.mkt")
    if ! run; then echo "network $i failed" >&2; grep -v ' ok$' "$tmp/out" | head -20 >&2; exit 1; fi
    grep -q " $written of $written tests and examples passed$" "$tmp/out" || { echo "network $i did not run $written tests" >&2; exit 1; }
    if [ "$i" = 15 ]; then
        # This answer is known by hand. Another one has to fail.
        grep -q '^    assert answer == 9u8;$' "$tmp/package/src/networks.mkt"
        sed 's/^    assert answer == 9u8;$/    assert answer == 8u8;/' "$tmp/package/src/networks.mkt" > "$tmp/changed"
        mv "$tmp/changed" "$tmp/package/src/networks.mkt"
        if run; then echo "a wrong answer passed" >&2; exit 1; fi
        grep -q 'test `networks::standard_graph0` failed' "$tmp/out" || { cat "$tmp/out" >&2; exit 1; }
    fi
    tests=$((tests+written))
    i=$((i+1))
done
[ "$tests" = 163 ] || { echo "expected 163 emitted tests, found $tests" >&2; exit 1; }
echo "Graph networks: $count networks and $tests tests passed"
