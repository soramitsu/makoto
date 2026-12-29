#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/signed_abi
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
cat >core <<'JSON'
{"fns":[{"name":{"module":"@builtin","name":"println"},"intrinsic":"Println"},
{"name":{"module":"probe","name":"raw16"},"intrinsic":null},
{"name":{"module":"probe","name":"raw8"},"intrinsic":null}]}
JSON
cat > code <<'C'
static uint32_t mk_fn1(uint16_t v0);
static uint32_t mk_fn2(uint8_t v0);
C
# Compare bytes so a JSON implementation cannot round a 64-bit register.
cat > expected <<'CASES'
[{"id":1,"bits":16,"name":"probe::raw16","cases":[[0,true],[65535,true],[4294934528,false],[9223372036854808576,true]]},{"id":2,"bits":8,"name":"probe::raw8","cases":[[0,true],[255,true],[4294967168,false],[9223372036854775936,true]]}]
#define main abi_probe_main
#include "library.c"
#undef main
__attribute__((used,visibility("default"))) void (*const makoto_core_entries[])(void) = {0, (void(*)(void))mk_fn1, (void(*)(void))mk_fn2};
CASES
"$bin" core code > actual
cmp expected actual
refuse() {
    rc=0
    "$bin" "$1" "$2" > partial 2> error || rc=$?
    test "$rc" = 1 && test ! -s partial && test -s error
}
for change in 'del(.fns[0].intrinsic)' '.fns[1].intrinsic="Println"' 'del(.fns[2])' \
    '.fns[2].name.name="raw16"' '.fns[2].name.module="other"' '.fns[1].name.name="raw32"'; do
    jq "$change" core > changed
    refuse changed code
done
for change in 's/uint8_t/int8_t/' 's/uint16_t/uint32_t/' 's/mk_fn2/mk_fn3/'; do
    sed "$change" code > changed
    refuse core changed
    grep -q 'unexpected C parameter representation' error
done
echo "Checked eight register samples, the retained entry table and nine refusals."
