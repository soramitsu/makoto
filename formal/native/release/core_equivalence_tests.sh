#!/bin/sh
# The Core-table controls run everywhere. Apple ld supplies a real, unexecuted
# ARM64 fixture for ABI-pointer and linked-library controls on Darwin.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/test-transfer.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cd "$tmp"
build() {
    mkdir "$1"
    cp -R "$here/../$1/Kamotsu.toml" "$here/../$1/src" "$1/"
    "${KAMOTSU:-kamotsu}" --package "$1" build >&2
}
reject() {
    reason=$1
    shift
    if "$@" > partial 2> error || [ -s partial ] || ! grep -qF "$reason" error; then
        echo "expected rejection for $reason" >&2
        cat error >&2
        exit 1
    fi
}
build core_tables
tables=core_tables/target/debug/core_tables
jq -acS . > before <<'JSON'
{"package":"m","files":["m.mkt"],"entry":null,"spec_fns":[],"lemmas":[],"types":[],"consts":[],
 "fns":[{"body":[1],"intrinsic":null,"span":{"file":0,"lo":0,"hi":1}}],
 "examples":[{"name":{"module":"m","name":"@example0"},"callee":0,"args":[1],
              "positive":true,"span":{"file":0,"lo":2,"hi":3}}]}
JSON
jq -acS '.examples=[(.examples[0] | .args=[7]),
                    (.examples[0] | .name.name="@example1" | .span.hi=5)] |
         .consts=[{name:{module:"m",name:"E"},public:false,value:7}]' before > after
"$tables" compare before after > additions
jq -e '.added_examples==1 and .added_private_constants==["m::E"]' additions >/dev/null
for edit in '.fns[0].span.hi=2' '.fns[0].body=[true]'; do
    jq -acS "$edit" before > changed
    reject "executable Core" "$tables" compare before changed
done
jq -acS '.examples[0].positive=false' before > changed
reject "source example" "$tables" compare before changed
jq -acS '.consts[0].value=8' after > changed
reject "existing constant" "$tables" compare after changed
jq -acS '.examples += .examples' before > duplicate
reject "source example" "$tables" compare duplicate before
echo "Checked Core additions and five rejected transfers"
[ "$(uname -s)" = Darwin ] || exit 0
build image
reader=image/target/debug/image
cat > probe.c <<'C'
#include <stdio.h>
void mk_fn0(void) { puts("example"); }
void another(void) { puts("unused"); }
void (*const makoto_core_entries[])(void) = { TARGET };
C
for name in mk_fn0 another; do
    cc -arch arm64 -dynamiclib -Wl,-no_fixup_chains -Wl,-no_adhoc_codesign \
        -DTARGET="$name" probe.c -o "$name.dylib"
done
"$reader" linked mk_fn0.dylib before mk_fn0.dylib after > linked.json
jq -e '.linked_core_entries==1 and .linked_generated_entries==1 and
       .core_sha256!=.reference_core_sha256' linked.json >/dev/null
reject "linked library bytes differ" "$reader" linked mk_fn0.dylib before another.dylib after
reject "Core entry table" "$reader" linked another.dylib before another.dylib after
jq -acS '.fns[0].intrinsic="PrintInt"' after > changed
reject "Core entry table" "$reader" linked mk_fn0.dylib before mk_fn0.dylib changed
echo "Checked retained ABI entries and three rejected bindings"

# Verify the public command on a differently formatted candidate. The raw
# digest must include whitespace, even though the comparison ignores it.
jq . after > pretty
"$here/core_equivalence.sh" mk_fn0.dylib before mk_fn0.dylib pretty report
jq -e --arg first "$(shasum -a 256 < before | cut -d ' ' -f 1)" \
    --arg second "$(shasum -a 256 < pretty | cut -d ' ' -f 1)" \
    --arg image "$(shasum -a 256 < mk_fn0.dylib | cut -d ' ' -f 1)" \
    '.reference_core_sha256==$first and .core_sha256==$second and .image_sha256==$image and
     .added_private_constants==["m::E"] and .added_examples==1 and .linked_core_entries==1' \
    report >/dev/null
