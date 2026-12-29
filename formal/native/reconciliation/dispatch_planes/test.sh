#!/bin/sh
# Synthetic dispatch rows, source guards and optional local Lean checks.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/dispatch_planes
else
    bin=$(CDPATH="" cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}

proofs=${MAKOTO_TEST_RETAIL_LEAN:-}
lean=${MAKOTO_TEST_LEAN_BIN:-}
if test -n "$proofs" && test -n "$lean"; then
    proofs=$(CDPATH='' cd "$proofs" && pwd)
    lean=$(CDPATH='' cd "$lean" && pwd)
fi
cd "$dir"
reject() {
    reason=$1
    shift
    rc=0
    "$bin" "$@" >out 2>err || rc=$?
    test "$rc" = 1
    test ! -s out
    test "$(cat err)" = "$reason"
}
"$bin" fixture >rows
"$bin" indices >selected
"$bin" columns rows >planes
"$bin" render rows selected >module
test "$(digest rows)" = 4d9d5c26fed614e9bd0f5b5e19b597d9031da2fd2ebb2702c20efef4cd2cc09a
test "$(digest selected)" = b6a586b4161de2c97a91a026c10d0e435cddf4d17c85376be251bc400c40f7f3
test "$(digest planes)" = 6c02a7c29e37477a77494fe7c18f10a8bc244bd91c74f740dc7c699fe38f199b
test "$(digest module)" = 95b6534888363e725b87fb620ec59b584142cd61c25f7aea264e48bb1f387e3f
test "$("$bin" roundtrip planes)" = 2815
reject 'different C dispatch projection' source rows selected
cp planes changed
printf '\124' | dd of=changed bs=1 seek=0 conv=notrunc 2>/dev/null
reject 'changed decoder bit' roundtrip changed
cp planes changed
printf '\212' | dd of=changed bs=1 seek=22527 conv=notrunc 2>/dev/null
reject 'changed decoder bit' roundtrip changed

for edit in 's/^\[\[[^]]*\],/[/' 's/\]\]$/],null]/'; do
    sed "$edit" rows >changed
    reject 'wrong number of clauses' columns changed
done
for edit in 's/^\[\[[^]]*\],/[null,/' 's/null,null,null/[1,1,0],null,null/'; do
    sed "$edit" rows >changed
    reject 'different mode dispatch' columns changed
done
for pair in 1,2 4294967296,0 -1,0 1,-1 1,true; do
    sed "s/2654435761,0,0/$pair,0/" rows >changed
    reject 'invalid decoder test' columns changed
done
for edit in 's/,64\]/]/' 's/0,1,2/2,1,0/' 's/0,1,2/1,1,2/' 's/,64\]/,96909]/'; do
    sed "$edit" selected >changed
    reject 'wrong retained edge indices' render rows changed
done

cat >dispatch.c <<'C'
if ((z__A64 != zenc)) goto case_0;
  z = zExecuteA64(zarg);
  case_0: ;
if ((z__A32 != zenc)) goto case_1;
  z = zExecuteA32(zarg);
  case_1: ;
if ((z__T16 != zenc)) goto case_2;
  z = zExecuteT16(zarg);
  case_2: ;
if ((z__T32 != zenc)) goto case_3;
  z = zExecuteT32__1(zarg);
  case_3: ;
C
test "$("$bin" modes dispatch.c)" = '["zExecuteA32","zExecuteT16","zExecuteT32__1"]'
for edit in 's/z__A32/z__A64/' 's/case_0: ;/case_4: ;/' '1s/!= zenc/== zenc/'; do
    sed "$edit" dispatch.c >changed
    reject 'different encoding guards' modes changed
done
sed 's/zExecuteT16/zExecuteA64/' dispatch.c >changed
reject 'encoding dispatched to another implementation' modes changed

# An actual first fetch must close the check. A word satisfying the
# first excluded clause must reopen precisely the kernel decision.
if test -n "$proofs" && test -n "$lean"; then
    for word in 0xd102c3ff 0xd503219f; do
        cat >Probe.lean <<LEAN
import HiddenDispatch
open NiuePay.HiddenDispatch
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
example : (denied [(0,$word)]).testBit 0 = true := by decide +kernel
LEAN
        rc=0
        LEAN_PATH="$dir:$proofs" "$lean/lean" -j1 -s65536 -DwarningAsError=true Probe.lean >log 2>&1 || rc=$?
        if test "$word" = 0xd102c3ff; then
            test "$rc" = 0 || { cat log; exit 1; }
        else
            test "$rc" = 1
            grep -F 'Probe.lean:5:' log >/dev/null
            grep -F decide log >/dev/null
        fi
    done
fi
