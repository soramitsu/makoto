#!/bin/sh
# Compare boot headers, controls, cumulative offsets and packet refusals.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
finished=
trap 'rm -rf "$dir"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/sail_packets
else
    bin=$(CDPATH="" cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}

cd "$dir"
reject() {
    reason=$1
    shift
    status=0
    "$bin" "$@" >out 2>err || status=$?
    # A crash or a missing program is no refusal.
    if [ "$status" != 1 ] || [ -s out ] || [ "$(cat err)" != "$reason" ]; then
        echo "expected \"$reason\" from $*, found status $status: $(cat err)" >&2
        exit 1
    fi
}

fixtures=$here/fixtures
for f in layout plan controls stops report; do gzip -dc "$fixtures/$f.gz" >"$f"; done
"$bin" boot layout >prefixes
test "$(digest prefixes)" = 2439982ad3aa2ca8d3433afd7dabc7ae6677c114bd17352cfbcbad246d86586e
cp layout bad
printf '\002' | dd of=bad bs=1 count=1 conv=notrunc 2>/dev/null
reject 'wrong boot image' boot bad

"$bin" profile 20069980 >out
cmp out controls
"$bin" controls controls >out
cmp out report
"$bin" sweep controls >changes
test "$(digest changes)" = e33431b3fc6b08785827ba57f5b1fff796c6dd13910c4150fa7ab1ab1a875552
head -c 711 controls >bad
reject 'wrong control file size' controls bad
cp controls bad
printf x >>bad
reject 'wrong control file size' controls bad
cp controls bad
printf '\001' | dd of=bad bs=1 seek=704 conv=notrunc 2>/dev/null
reject 'wrong control observation changed have_exception' controls bad

"$bin" stops plan stops >out
cmp out stops
head -c 356 stops >bad
reject 'wrong cumulative checkpoint offsets' stops plan bad
cat stops >bad
tail -1 stops >>bad
reject 'wrong cumulative checkpoint offsets' stops plan bad
awk '{line[NR]=$0} END{for(i=NR;i;i--) print line[i]}' stops >bad
reject 'wrong cumulative checkpoint offsets' stops plan bad
sed 's/2 3 0x42/2 1 0x42/' stops >bad
reject 'wrong cumulative checkpoint offsets' stops plan bad
sed 's/0x41/0x42/' stops >bad
reject 'wrong cumulative checkpoint offsets' stops plan bad
cp plan bad
printf '\002' | dd of=bad bs=1 seek=32 conv=notrunc 2>/dev/null
printf '\000' | dd of=bad bs=1 seek=48 conv=notrunc 2>/dev/null
reject 'wrong cumulative checkpoint offsets' stops bad stops

observe() {
    "$bin" requests "$1" >requests.bin
    test "$(digest requests.bin)" = "$2"
    "$bin" check "$1" "$fixtures/$3.json" >out
    cmp out "$fixtures/$3.json"
    sed "$4" "$fixtures/$3.json" >bad
    reject 'unexpected Sail observation' check "$1" bad
}
observe basic 85eb2c7d1c1b7303f299d2c0e5eb20a9da6e4693c5a383a1f80c3a58cfe114f3 basic 's/fresh/wrong/'
observe archive da17eeb1bee7b591cbd7d0508b91361ab3a4d419af021c26282fa05ffdfc9974 archive.synthetic 's/20069980/20069979/'
observe transport a1d1482ba8f54c9cea19ac7133e24c62a1a9581b05dd1c229101678084d40759 transport.synthetic 's/false/true/'

# The independent replay assembles its request from a linked image and
# the trial columns. Use a blank image of the measured extent here.
reject 'different retail fixture' retail-boot layout plan
if [ -n "${MAKOTO_TEST_STEP_TRIALS:-}" ]; then
    "$MAKOTO_TEST_STEP_TRIALS" retail >columns
    dd if=/dev/zero of=image bs=537352 count=1 2>/dev/null
    "$bin" retail-boot image columns >request
    test "$(digest request)" = b439d9002d4b194d92d4badeb2386468ef9028008db475d7cccec3f375ffa030
    printf '\377' | dd of=columns bs=1 seek=0 conv=notrunc 2>/dev/null
    reject 'different retail fixture' retail-boot image columns
fi

# Both boot records share one body. The recording uses the opening header.
dd if=/dev/zero of=payload bs=42 count=1 2>/dev/null
"$bin" boot-data layout payload >pair
cat prefixes payload >expected
cmp pair expected
reject 'wrong boot image' boot-data layout controls
mkdir recording
tail -c +1025 pair >recording/opening.bin
cp stops recording/steps.log
reject 'invalid control observations' replay layout payload plan recording 0
cp controls recording/control.bin
"$bin" replay layout payload plan recording 0 >meta
for i in 1 2 3 4 5 6; do
    reject "$(jq -r ".[$i]" "$fixtures/archive.synthetic.json")" replay layout payload plan recording "$i"
done

# Captured from the former driver with 33 synthetic segment summaries.
gzip -dc "$fixtures/segments.json.gz" >pieces
"$bin" attach pieces meta >full
test "$(digest full)" = 9786dbbbdffec2ca5f61712dafb87dc550c26210bf6152107eff095b8be5b8ac
for change in '.segments |= .[1:]' '.segments[4].index = 5' 'del(.segments[2].request_sha256)'; do
    jq -c "$change" pieces >bad
    reject 'incomplete segment record' attach bad meta
done
reject 'incomplete segment record' attach pieces pieces

printf '[true,true,true,false,true]' >flags
test "$("$bin" execution flags)" = 'fresh uninterrupted Sail execution'
printf '[true,false,false,true,true]' >flags
test "$("$bin" execution flags)" = 'archive consistency only'
printf '[true,true,false,true,true]' >flags
reject 'choose fresh execution or archived responses' execution flags

printf '{"image_sha256":"arm","sha256":"pcs"}' >identity
printf '{"image":"arm","pc_sha256":"pcs","registers":[1,2],"sites":[3],"excluded":[],"excluded_all":[4]}' >support
"$bin" register-record support >summary
test "$(cat summary)" = "{\"total\":2,\"sites\":1,\"excluded\":0,\"excluded_all\":1,\"sha256\":\"$(digest support)\"}"
test "$("$bin" binding identity support)" = ok
printf 'register source\n' >regs
printf 'graph source\n' >graph
"$bin" sources "$here/.." "$here/continuous.json" identity support regs graph >sources.json
jq -e --slurpfile schedule "$here/continuous.json" 'keys_unsorted == ($schedule[0] | keys_unsorted)
    and .HiddenRegisters == "register source\n" and .HiddenGraph == "graph source\n"' sources.json >/dev/null
for name in arm pcs; do
    sed "s/$name/stale/" identity >bad
    reject 'unbound register support' binding bad support
    reject 'unbound register support' sources "$here/.." "$here/continuous.json" bad support regs graph
done
echo 'Checked the boot pair, 89 control edits, 33 checkpoints, register bindings and synthetic archive and transport cases.'
finished=yes
