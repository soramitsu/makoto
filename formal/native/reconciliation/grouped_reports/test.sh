#!/bin/sh
# Verify Lean projections, grouped report bindings and the clock gate.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/grouped_reports
else
    bin=$(CDPATH="" cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}

if [ -n "${GROUPED_ARCHIVE:-}" ]; then GROUPED_ARCHIVE=$(CDPATH="" cd -- "$GROUPED_ARCHIVE" && pwd); fi
cd "$dir"
reject() {
    reason=$1
    shift
    if "$bin" "$@" >out 2>err; then exit 1; fi
    test ! -s out
    test "$(cat err)" = "$reason"
}

fixtures=$here/fixtures
gzip -dc "$fixtures/batch.gz" >batch
gzip -dc "$fixtures/scalar.gz" >scalar
"$bin" helper batch scalar >out
cmp out "$fixtures/expected.lean.txt"
cp scalar changed
printf '\160\000' | dd of=changed bs=1 seek=1 conv=notrunc 2>/dev/null
"$bin" helper batch changed >out
test "$(digest out)" = 6eb2cb61a3d7794658c2fa7d23a34e1a885618826410b9ea21fcba55ec4224bf
cp scalar changed
printf '\000\000\000\000' | dd of=changed bs=1 seek=60 conv=notrunc 2>/dev/null
reject 'incomplete EXT inventory' helper batch changed
cp scalar changed
head -c 4 scalar | dd of=changed bs=1 seek=64 conv=notrunc 2>/dev/null
reject 'incomplete EXT inventory' helper batch changed
head -c 6107 scalar >short
reject 'wrong helper region size' helper batch short
head -c 1687 batch >short
reject 'wrong helper region size' helper short scalar

"$bin" requests "$here/../study_reports/plan.json" >requests
test "$(digest requests)" = 528cb76e10c79d896ca10f764426f521fc195addb64323d57b4da1320e5c3e64
"$bin" check "$fixtures/study.json" >out
cmp out "$fixtures/study.json"
sed 's/false/true/' "$fixtures/study.json" >bad
reject 'unexpected timing observation' check bad

edit() {
    "$bin" change "$original" "$1" >changed
    reject "$2" chain changed
}
mutations() {
    original=$1
    edit target 'wrong scalar function'
    edit layout 'unbound grouped batch'
    edit sections 'different linked sections'
    edit guards 'incomplete scalar refinement'
    edit selector 'wrong instruction coverage'
    edit retail 'incomplete retail execution'
    edit region 'incomplete independent comparison'
    edit masks 'different operand evidence'
}
for kind in chain slices; do
    gzip -dc "$fixtures/$kind.synthetic.gz" >"$kind"
    "$bin" "$kind" "$kind" >out
    cmp out "$fixtures/$kind-summary.json"
done
mutations chain
echo 'Checked 21 Lean instruction sites, 30 timing observations, two synthetic link pairs and eight report edits.'
if [ -n "${GROUPED_ARCHIVE:-}" ]; then
    "$bin" chain "$GROUPED_ARCHIVE/chain.json" >chain-report
    mutations "$GROUPED_ARCHIVE/chain.json"
    if [ -f "$GROUPED_ARCHIVE/slices.json" ]; then
        "$bin" slices "$GROUPED_ARCHIVE/slices.json" >slices-report
    fi
    echo 'Checked retained grouped reports.'
fi
