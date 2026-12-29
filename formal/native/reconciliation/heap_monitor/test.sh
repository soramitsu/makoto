#!/bin/sh
# Check monitor counters, wire edits, and the expected live hook diagnostics.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/heap_monitor
else
    bin=$(CDPATH="" cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
fixtures=$here/fixtures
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

for input in "$fixtures"/*.gz; do
    gzip -dc "$input" >"$(basename "$input" .gz)"
done

change() {
    cp "$1" changed
    printf '%b' "$3" | dd of=changed bs=1 seek="$2" conv=notrunc 2>/dev/null
}

# Both captures have two register snapshots. The longer run also
# exercises a plausible decrement of every pinned counter.
for profile in short full; do
    expected=1423
    if test "$profile" = full; then expected=$((1391+2052393225+35803)); fi
    test "$("$bin" counts "$profile.counts" "$profile.request")" = "$expected"
    "$bin" wire "$profile.wire" "$profile.counts" >proposals
    cmp "$fixtures/$profile.edits" proposals
    : >refusals
    while read -r _; do printf '\1' >>refusals; done <proposals
    "$bin" verify "$profile.wire" "$profile.counts" refusals >report
    cmp "$fixtures/$profile.report" report
    : >empty
    reject 'missing wire verdict' verify "$profile.wire" "$profile.counts" empty
    change refusals 1 '\0000'
    reject 'accepted heap mutation' verify "$profile.wire" "$profile.counts" changed
done
change short.counts 72 '\0001'
reject 'inconsistent heap counters' counts changed short.request
change full.counts 56 '\0000'
reject 'different full-run heap counters' counts changed full.request
reject 'bad heap sample request or counters' counts empty full.request
"$bin" image image.header image.addresses full.wire >report
cmp "$fixtures/image.report" report
change image.header 104 '!'
reject 'different register image layout' image changed image.addresses full.wire
change full.wire 48 '\0000'
reject 'different image slide' image image.header image.addresses changed
# Place the first indirect block inside the slid common section.
change full.wire $((16+1391*72+32)) '\0000\0200\0000\0001'
reject 'indirect alias of linked sections' image image.header image.addresses changed

"$bin" source source
change source 0 '\0000'
reject 'different source control verdict' source changed
test "$("$bin" keys)" = 0123456789abcde
test "$("$bin" live live)" = '{"passed":2,"rejected":13}'
change live 8 '\0001'
reject 'failed live control' live changed
change live $((40+80)) '\0001'
reject 'missing live transition' live changed
change live $((136*2+8)) '\0000'
reject 'failed negative control' live changed

# The first-instruction fixture preserves the captured layout and serials
# at deterministic addresses. Test it without changing either layout pin.
dd if=short.request of=sample bs=8 count=1 2>/dev/null
"$bin" decode first.wire first.counts sample >report
cmp "$fixtures/first.report" report
reject 'short frame prefix' decode empty first.counts sample
reject 'different linked register placement' decode short.wire short.counts sample
change first.wire 16 '\0001'
reject 'different static register bank' decode changed first.counts sample
change first.wire $((16+1391*72+48)) '\0000'
reject 'invalid extent or alignment' decode changed first.counts sample
change first.wire $((16+1887*72+16+56)) '\0001'
reject 'different allocation and access extents' decode changed first.counts sample
"$bin" timeline first.epoch first.packet first.packet >reply
grep -q '"rejected":645$' reply
change first.epoch 0 '\0001'
reject 'different epoch timeline' timeline changed first.packet first.packet
change first.packet 0 '\0000'
reject 'wrong instruction or architectural effect' timeline first.epoch changed first.packet
ln -s first.wire heap.bin
reject 'bad heap snapshots' epoch .
rm heap.bin
if [ -n "${MAKOTO_TEST_EPOCH_RUN:-}" ]; then
    "$bin" mutations "$MAKOTO_TEST_EPOCH_RUN" >epoch.json
    grep -q '"rejected": 645' epoch.json
fi
echo 'Checked both storage forests, allocation epochs and first instruction controls.'
