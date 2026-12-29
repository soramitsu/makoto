#!/bin/sh
# The token digests come from the independent Python reader on Sail 0.19.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/register_paths
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi

cd "$work"
refuse() {
    rc=0
    "$bin" "$@" >out 2>err || rc=$?
    test "$rc" = 1
    test ! -s out
    test "$(cat err)" = 'invalid Arm register path'
}
modes=$here/modes.json
lib=$here/library.json
jq '.sail' "$modes" >sail
test "$("$bin" sail "$modes" sail)" = '[]'
for edit in 'del(.HaveAArch64)' '.ELIsInHost |= sub("E2H";"TGE")' \
    '.EL2Enabled |= sub("==";"= =")' '.SCR_GEN_read |= sub("64";"32")'; do
    jq "$edit" sail >bad
    refuse sail "$modes" bad
done

jq '.generated | .zSCR_GEN_read |= (sub("SOURCE_POSITION";"src/v8_base.sail:42.22-42.23") |
    gsub("zghz32";"zghz359")) | .zELIsInHost |= gsub("case_2";"case_47")' "$modes" >c
test "$("$bin" generated "$modes" c)" = '["zghz359","zghz33","zghz34"]'
jq -r .zHaveAArch64 c >a64
test "$("$bin" a64 "$modes" a64)" = ok
sed 's/zFEAT_AA64EL2/zFEAT_AA64EL1/' a64 >bad
refuse a64 "$modes" bad
for edit in '.zSCR_GEN_read |= sub("42.23";"43.23")' '.zSCR_GEN_read |= sub("42.22";"42.21")' \
    '.zSCR_GEN_read |= gsub("zghz33";"zghz359")' '.zELIsInHost |= sub("case_47";"case_48")' \
    '.zELIsInHost |= gsub("case_47";"case_1")' '.zELIsInHost |= sub("goto";"return")' \
    '.zIsSecureEL2Enabled |= sub("zEL3";"zEL2")'; do
    jq "$edit" c >bad
    refuse generated "$modes" bad
done

jq --slurpfile digests "$here/tests/tokens.json" \
    '{inputs,declarations,tokens_sha256:$digests[0],controls}' "$lib" >record
test "$("$bin" verify "$lib" record)" = ok
for edit in '.inputs["sail.h"]="0"*64' '.declarations |= reverse' 'del(.controls[5])' \
    '.tokens_sha256.safe_rshift="1"*64' '.extra=[]'; do
    jq "$edit" record >bad
    refuse verify "$lib" bad
done
jq 'del(.templates.safe_rshift)' "$lib" >bad
refuse verify bad record
refuse project "$lib" sail c record
if [ -n "${SAIL_RUNTIME:-}" ]; then
    "$bin" project "$lib" "$SAIL_RUNTIME/sail.c" "$SAIL_RUNTIME/sail_failure.c" "$SAIL_RUNTIME/sail.h" >receipt
    jq -S . receipt >actual
    jq -S . record >expected
    cmp actual expected
    sed 's/x >> n/x << n/' "$SAIL_RUNTIME/sail.c" >bad
    refuse project "$lib" bad "$SAIL_RUNTIME/sail_failure.c" "$SAIL_RUNTIME/sail.h"
fi
echo 'Matched register mode paths, scratch names, runtime token digests and mutation controls.'
