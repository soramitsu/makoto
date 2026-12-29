#!/bin/sh
# Exercise guard dictionary round trips and lifetime checks.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/heap_guards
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

# Small values as little-endian words. The only large fixture word
# is an address whose end wraps when the size is added.
words() {
    for n in "$@"; do
        if test "$n" = wrap; then
            printf '\370\377\377\377\377\377\377\377'
        else
            printf '%b' "$(printf '\\0%03o\\0%03o\\0%03o' "$((n%256))" "$((n/256%256))" "$((n/65536))")"
            printf '\0\0\0\0\0'
        fi
    done
}
words 1410 2 16 14 3 0 0 >counters
cp counters pin
printf eacf2ad6dc5589606518a6da5761aae399e6c68b02372168b761922603773ce8 >>pin
cp counters table
words 1400 8 8 1 >>table
reject 'different allocation counters' table table pin
last() {
    cp table candidate
    words "$@" >>candidate
}
last 1410 16 16 0
test "$("$bin" table candidate pin)" = verified
last 1410 16 16 1
reject 'different allocation inventory' table candidate pin
for row in "1400 8 8 1" "1411 16 16 0" "1410 wrap 16 0" "1410 0 16 0" "1410 16 0 0" "1410 16 16 2"; do
    last $row
    reject 'invalid initial or final block' table candidate pin
done

# Keep all allocator events, both identical initializations, and the
# first and last occurrence of every guard. The root has two leaves.
for tag in 4 2 0 2 4 3 3 1 2 4; do words "$tag" 0 0 0 0 0 0 0 0; done >events
: >empty
"$bin" compress events empty >wire
words 8 0 0 1 0 2 3 5 0 6 0 7 0 8 0 9 0 1 1 6 0 0 1 0 7 0 0 2 1 6 0 1 >expected
cmp wire expected
reject '' compress empty empty
words 0 4 11 0 0 >cuts
reject '' compress events cuts
printf '\0\1\2\5\6\7\10\11' >anchors
printf '\4\2\0\2\4\3\3\1\2\4' >normal
printf '\4\2\0\4\2\3\3\1\2\4' >swapped
"$bin" roundtrip anchors normal swapped
reject 'unexpected dictionary expansion' roundtrip anchors normal normal
sh "$here/dictionary.sh" "$bin" "$dir" >/dev/null
head -c 255 wire >bad
reject 'lossy guard dictionary' expand events bad
cp wire bad
words 8 | dd of=bad bs=1 seek=24 conv=notrunc 2>/dev/null
reject 'lossy guard dictionary' expand events bad
cp wire bad
words 2 | dd of=bad bs=1 seek=240 conv=notrunc 2>/dev/null
reject 'lossy guard dictionary' expand events bad

# Only the fields needed to choose the edits are populated here.
dd if=/dev/zero of=single bs=72 count=3890 2>/dev/null
words 75502 120 | dd of=single bs=1 seek=$((53*72+8)) conv=notrunc 2>/dev/null
words 75511 192 8 1 | dd of=single bs=1 seek=$((154*72+8)) conv=notrunc 2>/dev/null
words 248 | dd of=single bs=1 seek=$((158*72+64)) conv=notrunc 2>/dev/null
"$bin" single-plan single >plan
cmp "$fixtures/single.edits" plan
printf 'trace := <2810,3890,75501,...>' >projection
"$bin" single-check "$fixtures/single.report" projection
reject 'wrong heap projection' single-check "$fixtures/single.report" empty

dd if=/dev/zero of=prefix bs=1 count=0 seek=$((442036*72)) 2>/dev/null
reject '' prefix-plan prefix
{ words 0; printf '\0\0\0\0\1\0\0\0'; } | dd of=prefix bs=1 seek=72 conv=notrunc 2>/dev/null
{ words 4; printf '\0\0\0\0\1\0\0\0'; } | dd of=prefix bs=1 seek=144 conv=notrunc 2>/dev/null
{ words 4; printf '\1\0\0\0\1\0\0\0'; } | dd of=prefix bs=1 seek=360 conv=notrunc 2>/dev/null
"$bin" prefix-plan prefix >plan
cmp "$fixtures/prefix.edits" plan
"$bin" prefix-check "$fixtures/prefix.report" empty

for profile in single prefix; do
    report=$fixtures/$profile.report
    sed '1s/^/0/' "$report" >bad
    reject 'different heap coverage' "$profile-check" bad projection
    i=2
    while test "$i" -le "$(wc -l <"$report")"; do
        sed "${i}s/.*/accepted/" "$report" >bad
        reject 'unexpected heap control verdict' "$profile-check" bad projection
        i=$((i+1))
    done
    cat "$report" "$report" >bad
    reject 'extra heap control verdict' "$profile-check" bad projection
done

# The transcript of one real instruction with deterministic addresses.
# The two table digests and Lean digest came from the original reader.
mkdir step observed compact
for file in heap before after transient; do
    gzip -dc "$fixtures/step/$file.bin.gz" >"step/$file.bin"
done
pin=73d0067bca0b95f1a14025ba06343c7d8cb06202c930158a8749891895059835
printf '{\n  "heap_sha256": "%s"\n}\n' "$pin" >pretty.json
printf '{"heap_sha256":"%s"}' "$pin" >short.json
"$bin" single step observed pretty.json >observed/stats
"$bin" single step compact short.json >compact/stats
cmp "$fixtures/step/summary.json" observed/stats
cmp compact/stats observed/stats
cmp compact/entries observed/entries
cmp compact/operations observed/operations
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -d' ' -f1
    else shasum -a 256 "$1" | cut -d' ' -f1
    fi
}
test "$(digest observed/entries)" = 9f08387e30e5c4389b267412bae2efccee7daeb13116cd0ba8aa71ee485bf61c
test "$(digest observed/operations)" = af2bd527bf99c7f4e92e6fa6d6f2475fcef335a45adbb7d9c6c0d6981c95f6b7
if [ -z "${HEAP_WITNESSES:-}" ]; then
    mkdir witness
    cp -R "$here/../heap_witnesses/src" "$here/../heap_witnesses/Kamotsu.toml" witness/
    "${KAMOTSU:-kamotsu}" --package witness build >&2
    HEAP_WITNESSES=$dir/witness/target/debug/heap_witnesses
fi
"$HEAP_WITNESSES" expression 52 observed/entries >observed/lifetimes
"$HEAP_WITNESSES" expression 76 observed/operations >observed/trace
"$bin" source observed >observed/HeapTransientData.lean
test "$(digest observed/HeapTransientData.lean)" = f147c111cae4d26e53169c30b987440da33ed3dd707a443e1c527ba025bcf5b7
sh "$here/controls.sh" "$bin" "$dir/observed"
printf '{"heap_sha256":"changed"}' >wrong.json
reject 'different register snapshots' single step observed wrong.json
mv step/before.bin saved
ln -s ../saved step/before.bin
reject 'bad before.bin' single step observed short.json
rm step/before.bin
mv saved step/before.bin
printf '\000' | dd of=step/after.bin bs=1 seek=0 conv=notrunc 2>/dev/null
reject 'different allocation counters' single step observed short.json

# Both slices were reproduced by the trusted local entry build.
# The native command tries each of the 1,568 single-bit changes.
mkdir observer
cp "$fixtures/bank.bin" observer/
"$bin" bank-code observer >Bank.lean
test "$(digest Bank.lean)" = e125b61a692bef5a366c871562af8c129c2eaedb7aee81a2030b4ee86f491ea4
for off in 0 83 84 195; do
    cp "$fixtures/bank.bin" observer/
    printf '\377' | dd of=observer/bank.bin bs=1 seek="$off" conv=notrunc 2>/dev/null
    reject 'different observer code' bank-code observer
done
cp "$fixtures/bank.bin" observer/
printf x >>observer/bank.bin
reject 'invalid observer code' bank-code observer
rm observer/bank.bin
ln -s "$fixtures/bank.bin" observer/bank.bin
reject 'invalid observer code' bank-code observer
reject 'invalid opening.bin' prefix observer compact
printf x >observer/opening.bin
reject 'changed opening.bin' bank observer compact

# An incoming snapshot has its own scope. The prefix replaces that
# value in place and appends the measured fields in declaration order.
printf '[[],[],{},{"heap_sha256":"x","scope":"old","snapshots":[]}]' >compact/base
printf '{"heap.bin":"x"}' >compact/files
printf '{"events":442036,"heap_transient":8581,"resizes":113}' >compact/stats
printf '{"anchors":31520,"nodes":7997,"repeated":410516}' >compact/compression
"$bin" prefix-attendance compact/stats compact/compression >count
test "$(cat count)" = '442036 8581 113 31520 7997 410516'
"$bin" prefix-facts compact >facts
grep -q '^{"heap_sha256":"x","scope":"isolated entry segment,' facts
grep -q '"snapshots":\[\],"steps":96,"events":' facts
printf '{"heap.bin":"y"}' >compact/files
reject 'register snapshots changed' prefix-facts compact
printf '{"modules":{},"reports":116}' >reply
reject 'incomplete heap qualification' entry-result facts reply
