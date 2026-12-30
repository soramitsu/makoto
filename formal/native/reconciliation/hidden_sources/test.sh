#!/bin/sh
# Portable tests. The instruction image is synthetic and must fail the
# production image check even though it can exercise the packet writer.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if test "$#" = 0; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/hidden_sources
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
reject() {
    rc=0
    "$bin" "$@" >stdout 2>stderr || rc=$?
    test "$rc" = 1 && test ! -s stdout || exit 1
}
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}
printf changed >bad
"$bin" observations bad >obs
test "$(cat obs)" = '["wrong model snapshot","missing Sail register","incomplete function index",["V"],["A","O"],["O"]]'
for op in projection references selector index image object decoder live-model live-report; do reject "$op" bad; done
cat >case.c <<'EOF'
zop = zmergez3var.ztup1;
uint64_t zslice;
zslice = (safe_rshift(UINT64_MAX, 64 - 4) & (zop >> INT64_C(28)));
bool ztest;
ztest = (zslice == UINT64_C(0xb));
if (!(ztest)) {
  goto case_2;
}
set(&zSEE, INT64_C(23));
tmp = zdecode_example(zop);
EOF
"$bin" group case.c >packet
"$bin" labels packet >labels.json
"$bin" tests packet >tests.json
test "$(cat labels.json)" = '[["zdecode_example",23]]'
test "$(cat tests.json)" = '[[23,3,[[1,1,0,4,28],[2,2,1,11,0],[7,2,0,0,0]]]]'
sed 's/0xb/0b1011/' case.c >binary
"$bin" group binary >second
cmp packet second
sed 's/0xb/10/' case.c >different
"$bin" group different >second
if cmp -s packet second; then exit 1; fi
for edit in '/goto/d' '/zSEE/d' 's/tmp =/tmp +/' 's/zdecode_example/zwrong_example/'; do
    sed "$edit" case.c >broken
    reject group broken
done
{ cat case.c; echo 'case_2: ;'; cat case.c; } >duplicate
reject group duplicate
printf 'abcdwxyz' >words
printf '\004\000\000\000\000\000\000\000\004\000\000\000' >offsets
"$bin" fragment words offsets >sites
test "$(cat sites)" = '[[4296491008,1684234849],[4296491012,2054781047]]'
for offset in '\001\000\000\000' '\010\000\000\000' '\004\000' ''; do
    printf '%b' "$offset" >broken
    reject fragment words broken
done
printf '[[0,1],[2,1],[0,1024],[1,1024]]' >plan
{
    dd if=/dev/zero bs=13864 count=1 2>/dev/null
    printf '\377\203\000\321'
    i=0
    while test "$i" -lt 94; do printf '\037\040\003\325'; i=$((i+1)); done
    printf '\213\004\001\024'
    dd if=/dev/zero bs=280664 count=1 2>/dev/null
} >image
reject live-image image
reject sites image .
reject trial image plan 5
reject trial image broken 1
reject trial words plan 0
# These five byte digests were captured from the original Sail host.
i=0
for expected in \
    0f8039336b931d40c434b8962f8c00840b9a84d78b2057689d875e40bcdf9be3 \
    7d7dbc1de82baa39f6a7408d9cde559dcf9d6097865e8fbd4b6dd30af6734633 \
    162e8027b99cffbed018eb6ad09b460110ed4bdd5897df87ab095a91bea49472 \
    7baaeadf14d1ec030ba84db1af860e42ec87895310f0c2736475d62417e29e3a \
    0ec9052c5d13d4604e3bb1d02b97665eb973dbdee438d7e541c0025ddacbfc6c
do
    "$bin" trial image plan "$i" >bytes
    test "$(digest bytes)" = "$expected"
    i=$((i+1))
done
printf '{"registers":[],"sites":[],"support":[0],"excluded":[1],"support_all":[0,1],"excluded_all":[]}' >data
"$bin" registers data >columns
test "$(cat columns)" = '[[],[],[0],[1],[0,1],[]]'
reject graph data
reject archived data bad bad
reject record data image bad bad
reject dispatch bad destination
test ! -e destination
echo 'Checked decoder statements, PC offsets, graph columns and four Sail requests.'
