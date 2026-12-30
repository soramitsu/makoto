#!/bin/sh
# Replay independent captures of the former driver without running a model.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/segment_replay
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}
reject() {
    message=$1
    shift
    code=0
    "$bin" "$@" >out 2>err || code=$?
    test "$code" = 1
    test ! -s out
    test "$(cat err)" = "$message"
}
cd "$dir"
for name in bank spans payload state observed trace observations offsets lean; do
    gzip -dc "$here/fixtures/$name.gz" >"$name"
done

"$bin" request 1 bank spans payload >packet
test "$(digest packet)" = 19738a3cf225c9790e67cf3a1dc6234309aa98238c3329c365b4a1d03ffa1ad4
reject 'wrong segment request' request 0 bank spans payload
reject 'wrong segment request' request 1 bank spans state
dd if=offsets of=pcs bs=4 skip=1 count=2 2>/dev/null
test "$("$bin" boundary 1 trace observed state pcs pcs)" = ok
for offset in 0 8 16 24 799 800 4991; do
    cp observed bad
    printf '\177' | dd of=bad bs=1 count=1 seek="$offset" conv=notrunc 2>/dev/null
    case "$offset" in
        0|8|16) error='wrong execution extent 1' ;;
        24|799) error='register mismatch 1' ;;
        *) error='memory mismatch 1' ;;
    esac
    reject "$error" boundary 1 trace bad state pcs pcs
done
reject 'wrong PC sequence 1' boundary 1 trace observed state pcs offsets
sed 's/"sha256":"./"sha256":"x/' trace >bad
reject 'wrong PC sequence 1' boundary 1 bad observed state pcs pcs

"$bin" join observations offsets >checked
test "$(digest checked)" = 45744920c73c081144e6e4c9e7745f8527ae9b3f47c770755c64a2d85bf9af3e
reject 'wrong complete trace' join observations pcs
change() {
    jq -c "$1" observations >bad
    reject "$2" join bad offsets
}
change '.segments[31].entry.pc = "0x0"' 'disconnected segments'
change '.segments[2].index = 1' 'disconnected segments'
change '.steps += 1' 'wrong complete trace'
change '.prefix_count -= 1' 'wrong receipt partition'
change '.segments[0].trace.groups = 1' 'wrong receipt partition'
change '.segments[31].trace.suffix += 1' 'wrong receipt partition'
change '.segments[1].memory.objects.assessed_count.writes = 1' 'wrong publication or column writes'
change '.segments[32].memory.objects.result.written_extent -= 1' 'wrong publication or column writes'
change '.segments[7].memory.objects.kind.reads = -1' ''

printf 'fixture' >schedule
printf '{"mode":"archive consistency","source":{"test":true}}' >meta
"$bin" report meta schedule checked lean >publication
test "$(digest publication)" = 38eee28641319392805c740a634cc33fb5c1c632e4f49f51ece91e78c33696c6
sed 's/9fc2/0fc2/' lean >bad
reject 'wrong checkpoint data' report meta schedule checked bad
printf 'synthetic projection\n' >projection
"$bin" sources "$here/.." "$here/modules.json" projection >modules
jq -e --slurpfile names "$here/modules.json" 'keys_unsorted == ($names[0] | keys_unsorted)
    and .SegmentRetailData == "synthetic projection\n"' modules >/dev/null
printf '[true,true,true,false]' >flags
test "$("$bin" execution flags)" = 'fresh Sail replay'
printf '[false,false,false,true]' >flags
test "$("$bin" execution flags)" = 'archive consistency'
printf '[true,false,true,false]' >flags
reject 'fresh replay requires --snapshot --runtime --gmp' execution flags
printf '[false,true,false,true]' >flags
reject 'choose archive consistency or fresh Sail execution' execution flags
echo 'Checked segment packets, instruction streams, state joins, memory totals and report bytes.'
