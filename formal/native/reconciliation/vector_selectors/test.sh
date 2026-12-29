#!/bin/sh
# Compare candidate order, target selection and complete loop bindings.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/vector_selectors
else
    bin=$(CDPATH="" cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi

digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}
reject() {
    reason=$1
    shift
    if "$bin" "$@" >out 2>err; then exit 1; fi
    test ! -s out
    test "$(cat err)" = "$reason"
}

cd "$dir"
f=$here/fixtures
for name in routes sites definitions loops; do
    gzip -dc "$f/$name.json.gz" >"$name"
done
"$bin" issue "$f/candidates.json" >candidates
cmp candidates "$f/candidates.expected"
"$bin" select routes sites definitions >selected
test "$(digest selected)" = 51841ae3bf9930c9114a869212503a35ebc2c62baa6e40b21737d17e24b04076
sed 's/"miss":"end"/"miss":"changed"/' routes >wrong
reject 'different AdvSIMD dispatch or site inventory' select wrong sites definitions
sed 's/"zdecode_op_12":/"zdecode_missing":/' sites >wrong
reject 'different AdvSIMD dispatch or site inventory' select routes wrong definitions
sed 's/"routes":\[\[\[\]/"routes":[[[[10,1,0]]/' routes >wrong
reject 'different A64 route table' select wrong sites definitions
sed 's/\[13,7,64\]/[12,8,128]/g' routes >wrong
reject 'unexpected vector selector, retry or coverage' select wrong sites definitions

"$bin" bind "$f/loops.sail" loops "$f/priorities.json" >bindings
test "$(digest bindings)" = ab4720cd3a6b58b5ed91166e12cfdf9552a88d80de612b33255416c8c38a8d70
sed 's/FPCR_read/FPCR_write/' "$f/loops.sail" >wrong
reject 'unrecognized Sail conversion' bind wrong loops "$f/priorities.json"
sed 's/zghz3102/zghz3103/g' loops >wrong
reject 'unrecognized generated conversion' bind "$f/loops.sail" wrong "$f/priorities.json"
sed 's/zElem_set/zElem_read/' loops >wrong
reject 'unrecognized generated conversion' bind "$f/loops.sail" wrong "$f/priorities.json"
sed 's/251659264/251659265/' "$f/priorities.json" >wrong
reject 'unexpected immediate selection or retry' bind "$f/loops.sail" loops wrong
sed 's/asimdimm/changed/' "$f/loops.sail" >wrong
reject 'unexpected immediate selection or retry' bind wrong loops "$f/priorities.json"
echo 'Verified vector word order, dispatch coverage, conversion loops and refusals.'
