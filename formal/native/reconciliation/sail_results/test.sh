#!/bin/sh
# Check short and extended reports and the independent host observations.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/sail_results
else
    bin=$(CDPATH="" cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}

if [ -n "${SAIL_ARCHIVE:-}" ]; then SAIL_ARCHIVE=$(CDPATH="" cd -- "$SAIL_ARCHIVE" && pwd); fi
cd "$dir"
reject() {
    reason=$1
    shift
    if "$bin" "$@" >out 2>err; then exit 1; fi
    test ! -s out
    test "$(cat err)" = "$reason"
}

fixtures=$here/fixtures
"$bin" requests >requests
test "$(digest requests)" = ef7d51ebfc3dfd2b17769ec56ec92ec3ba2f5a6bcca8e8d2e74d8dce09c871df
"$bin" check "$fixtures/live.json" >out
cmp out "$fixtures/live.json"
sed 's/q25/q24/' "$fixtures/live.json" >bad
reject 'unexpected Sail observation' check bad

change() {
    "$bin" mutate "$1" "$2" >bad
    reject "$3" summary bad
}
short() {
    "$bin" single "$1" >short-links
    change short-links 0 'wrong image set'
    change short-links 1 'incomplete single-step replay'
    change short-links 2 'incomplete batch execution'
    change short-links 3 'missing Sail counter decisions'
    change short-links 4 'different batch results'
}
extended() {
    "$bin" extended "$1" >long-links
    change long-links 5 'missing branch coverage'
}

for kind in single extended; do
    gzip -dc "$fixtures/$kind.report.gz" >"$kind"
done
short single
extended extended
"$bin" summary short-links >out
cmp out "$fixtures/single.expected.json"
"$bin" summary long-links >out
cmp out "$fixtures/extended.expected.json"
gzip -dc "$fixtures/chain.machine.gz" >chain
gzip -dc "$fixtures/slices.machine.gz" >slices
"$bin" compare short-links chain slices >out
cmp out "$fixtures/single.expected.json"
sed 's/"words":4,/"words":3,/;s/"words":4}/"words":3}/' chain >bad
reject 'different machine archive' compare short-links bad slices
echo 'Checked 19 stream and emulator observations, 24 short calls and 506 extended calls on synthetic reports.'

if [ -n "${SAIL_ARCHIVE:-}" ]; then
    short "$SAIL_ARCHIVE/sail-single.json"
    if [ -f "$SAIL_ARCHIVE/sail.json" ]; then extended "$SAIL_ARCHIVE/sail.json"; fi
    if [ -f "$SAIL_ARCHIVE/chain.json" ]; then
        "$bin" compare short-links "$SAIL_ARCHIVE/chain.json" "$SAIL_ARCHIVE/slices.json" >out
    fi
    echo 'Checked the retained Sail reports.'
fi
