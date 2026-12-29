#!/usr/bin/env bash
# Reproduce the case lists from the independently computed reference.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
[[ $# == 1 ]] || { echo "usage: $0 path/to/process.c" >&2; exit 2; }
work=$(mktemp -d "${TMPDIR:-/tmp}/reserve-test.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
cp -- "$1" "$work/process.c"
cp -R "$here/Kamotsu.toml" "$here/src" "$work/"
cd "$work"
"${KAMOTSU:-kamotsu}" --package "$work" build >&2
export RESERVE_AUDIT="$work/target/debug/reserve_audit"
root=$(cd "$here/../../../../.." && pwd -P)
c="$root/crates/makoto-cgen/src"
r="$root/crates/makoto-interp/src"
"$RESERVE_AUDIT" byte_reserve process.c "$c/tasks.rs" "$c/emit_02.rs" "$r/builtins.rs" \
    "$r/layout.rs" "$r/exec.rs" "$r/sched.rs" "$root/std/intrinsics.spec.mkt" \
    "$here/../ByteReserve.lean" "$here/../WideReserve.lean" "$here/growth.c.in" "$here/decision.rs.in"
mv c.rows byte.rows
"$RESERVE_AUDIT" wide_reserve process.c
shasum -a 256 -c - <<'HASHES'
0efce3e8e821bcee597c5ca1711bf63cd8f5ec33d7020def689ef1c763cb7463  byte.rows
7f310ec58fa7a7bbe1622602c5b0ae1e5e386cd2407a9f123e0eeec5682cb8aa  c.rows
b5259ce9e4a8a054ba362fac6e01688ad1399fe90186f15b7a2f41a9ced8c06e  rust.rows
HASHES
"$here/check.sh" layout
for mode in byte_reserve wide_reserve byte_copy; do
    "$here/check.sh" "$mode" --c process.c
    sed -e 's/n <= \*cap - len/n < *cap - len/' -e 's/if (count) memcpy/if (count > 1) memcpy/' process.c > changed
    status=0
    "$here/check.sh" "$mode" --c changed 2> err || status=$?
    test "$status" = 1
    grep -qx 'invalid reservation or byte copy audit input' err
done
echo '24608' > decision.out
echo '12739 0 1 1 0 1 1' > missed
if "$RESERVE_AUDIT" outcomes missed decision.out 2> err; then exit 1; fi
grep -qx 'invalid reservation or byte copy audit input' err
