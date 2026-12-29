#!/bin/sh
# Replay recorded external ARM observations without any optional solvers.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/isa_checks
else
    bin=$(CDPATH="" cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}

cd "$dir"
"$bin" changes >changes
test "$(digest changes)" = 928114b506db9a16ad23b4b22f57d59bfb8a1a2b9b1154ee2433da6f5800face

check() {
    suite=$1
    if [ "$suite" = relocated ]; then
        "$bin" requests "$suite" "$here/summary.json" >requests
    else
        "$bin" requests "$suite" >requests
    fi
    test "$(digest requests)" = "$3"
    "$bin" check "$suite" "$here/$suite.json" >out
    test "$(cat out)" = "{\"suite\":\"$suite\",\"observations\":$2}"
    sed "$4" "$here/$suite.json" | tr -d '\n' >altered
    if cmp -s altered "$here/$suite.json"; then exit 1; fi
    if "$bin" check "$suite" altered >out 2>error; then exit 1; fi
    test ! -s out
    grep -Fxq 'unexpected ARM64 observation' error
}
check steps 78 16b4cebea43e116422e36b4a758d65625440f3a76732d1012680007fd20c235f \
    's/trial 3: pc mismatch/trial 4: pc mismatch/'
check safety 38 bc7dee462deb93f8c2504c105fcb265b64e4036072ae2d691ed63fcbda1a955c \
    's/313218680/313218681/'
check architecture 14 bb40f509e2ed91877312ceda49a612bacd069b9ef0f49b3a10890525794daa49 \
    's/"stores":2/"stores":1/'
check external 57 d501cca9e9a5dfa0e55addd3666c444fa169faf8711a2f47219e8a0bb0fa5437 \
    's/^\[1,1,/[1,0,/'
check relocated 23 3875626ffaabda6d1c432a7a9984539b09ff7e86a7b2c70c7b70535a228cf28c \
    's/"0x214c8"/"0x214cc"/'
printf '[]' >short
if "$bin" requests relocated short >out 2>error; then exit 1; fi
test ! -s out
echo 'Checked 210 ARM64 observations and 13 instruction edits.'
