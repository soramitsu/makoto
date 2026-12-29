#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    bin=$temp/target/debug/text_loans
else
    bin=$1
fi
project() {
    "$bin" "$1" "$here/control.lean.inc" "$here/validator.lean.inc" \
        "$here/write.lean.inc" "$here/memory.lean.inc"
}
reject() {
    jq "$1" "$here/fixture.json" > "$temp/change"
    if project "$temp/change" > "$temp/rejected" 2> "$temp/log" || test -s "$temp/rejected"; then
        echo "Unexpected result for $1" >&2
        exit 1
    fi
    grep -qx 'invalid Text fixture observations' "$temp/log"
}

project "$here/fixture.json" > "$temp/candidate"
test "$(shasum -a 256 < "$temp/candidate" | cut -d ' ' -f 1)" = \
    6ab43c787ccf8d478e4bd2030c9068b129932cf5f76ab7c24256a7d77f2f5f07
head -1 "$temp/candidate" | jq -e '
    (.sites | length) == 5 and (.memory_sites[0].bytes == 65535) and
    (.sites[2].compact_write_fits == false) and .sites[3].compact_write_fits and
    (.sites[4].unsigned_length_and_room == [[5,4],[750,3]])' >/dev/null
reject '.sites[2].layout = 0'
reject '.sites[3].start = 5'
reject '.text[1] += 1'
reject '.text[2] += 4'
reject '.short[2][173] = null'
reject 'del(.short[2][180])'
reject '.sites[4].guard_pc += 4'
reject '.sites[0].octets = [195]'
reject '.sites[2].compact_write_fits = true'
echo 'Text fixture loans, short-buffer comparisons and nine controls passed'

# The linked release and checked prologues have the same
# zero loop. A prefix alone cannot establish the epilogue or Unit ABI.
stack() {
    "$bin" "$1" "$2" "$3" "$here/initial.lean.inc"
}
reject_stack() {
    if stack "$@" >"$temp/rejected" 2>"$temp/log" || [ -s "$temp/rejected" ]; then
        echo "Unexpected stack result for $*" >&2
        exit 1
    fi
    grep -qx 'invalid Text fixture observations' "$temp/log"
}
flip() {
    cp "$1" "$temp/changed"
    byte=$(od -An -tu1 -j "$2" -N 1 "$1")
    printf '%02x' "$((byte ^ 1))" | xxd -r -p | dd of="$temp/changed" bs=1 seek="$2" conv=notrunc 2>/dev/null
}
cp "$here/closed.json" "$temp/release.json"
cp "$here/checked.json" "$temp/checked.json"
for mode in release checked; do
    xxd -r -p "$here/$mode.hex" > "$temp/$mode.words"
    stack --prefix "$temp/$mode.json" "$temp/$mode.words" > "$temp/$mode"
    digest=$(jq -j '.theorem' "$temp/$mode" | shasum -a 256 | cut -d ' ' -f 1)
    if [ "$mode" = release ]; then
        test "$digest" = 7465d97cec52b1446cadd8ef430333b2b19a804fc468ae357dce701c1504b8bc
    else
        test "$digest" = d981a077942fff212d7adf11c27d478db5279c99ce11ef7e3d6e53d553dc2003
    fi
    pc=0
    while [ "$pc" -lt 180 ]; do
        flip "$temp/$mode.words" "$pc"
        reject_stack --prefix "$temp/$mode.json" "$temp/changed"
        pc=$((pc+4))
    done
done
stack --closed "$here/closed.json" "$temp/release.words" > "$temp/closed"
jq -e '.text==64 and .temp==65608 and .capacity==65535 and .frame+.save==131200 and
       .machine_sha256=="add4765d7a105207169c9380022daa7448a48e0ed4461127a28f0140142a1d2d"' \
    "$temp/closed" >/dev/null
jq -j '.theorem' "$temp/release" > "$temp/prologue.lean"
jq -j '.theorem' "$temp/closed" | cmp "$temp/prologue.lean" -
for pc in 408 412 432 436 440 444 448 452 456; do
    flip "$temp/release.words" "$pc"
    reject_stack --closed "$here/closed.json" "$temp/changed"
done
for change in '.function.ret="Bool"' '.function.params=[0]' '.function.effects=["io"]' \
        '.function.requires=[0]' 'del(.function)' '.release=false' '.base+=4' '.failure+=4' \
        '.guard_slot+=8' '.probe_slot+=8' '.probe+=4' '.memcpy+=4'; do
    jq -c "$change" "$here/closed.json" > "$temp/edit"
    reject_stack --closed "$temp/edit" "$temp/release.words"
done
# Duplicate the first vector store and remove the loop increment.
cp "$temp/release.words" "$temp/changed"
dd if="$temp/release.words" of="$temp/changed" bs=4 skip=24 seek=25 count=1 conv=notrunc 2>/dev/null
reject_stack --closed "$here/closed.json" "$temp/changed"
cp "$temp/release.words" "$temp/changed"
printf '4a0100b1' | xxd -r -p | dd of="$temp/changed" bs=4 seek=28 conv=notrunc 2>/dev/null
reject_stack --closed "$here/closed.json" "$temp/changed"
stack --closed "$here/checked.json" "$temp/checked.words" > "$temp/checked-full"
jq -e '.text==80 and .temp==65624 and .capacity==65535 and .frame+.save==131216 and
       .machine_sha256=="e9e6a85bfaa1c768e1d663dc6125ad6a6a6344bc6231d4350e3fef14cc03b4a4"' \
    "$temp/checked-full" >/dev/null
jq -j '.theorem' "$temp/checked" > "$temp/checked.lean"
jq -j '.theorem' "$temp/checked-full" | cmp "$temp/checked.lean" -
for pc in 404 408 428 432 436 440 444 448 452; do
    flip "$temp/checked.words" "$pc"
    reject_stack --closed "$here/checked.json" "$temp/changed"
done
echo 'Matched both linked private frame initializers and return sequences. Rejected 122 changes.'

# Feed raw stack observations back into the closed-call checker. The
# validator result is an input to the remaining symbolic execution.
raw_refusal() {
    status=0
    "$bin" "$@" >"$temp/partial" 2>"$temp/diagnostic" || status=$?
    test "$status" = 1
    test ! -s "$temp/partial"
    test -s "$temp/diagnostic"
}
printf '\037\001\013\353\210\000\000\124\340\243\000\221\002\001\001\213\014\000\000\224' >"$temp/short"
cat >"$temp/abi" <<'JSON'
{"base":0,"utf":64,"size":65544,
 "types":[{"Slice":{"Int":"U8"}},{"Int":"Usize"},{"Enum":9},{"Struct":15}],
 "writer":{"modes":["RefMut","Value","Value","Ref"],"requires":[],"effects":[]},
 "validator":{"modes":["Ref","Value","Value"],"ret":"Bool","effects":[]},
 "short":{"modes":[],"ret":"Unit","requires":[],"effects":[]}}
JSON
"$bin" --setup "$temp/abi" "$temp/short" | jq -e '.site.pc==16 and .site.target==64 and .site.guard_pc==0' >/dev/null
for change in '.utf=16' '.size=65535' '.short.ret="Bool"' '.short.effects=["io"]' \
    '.writer.modes[0]="Ref"' '.validator.ret="Unit"' '.types[1].Int="U32"'; do
    jq "$change" "$temp/abi" >"$temp/changed"
    raw_refusal --setup "$temp/changed" "$temp/short"
done
printf '\001\000\000\224' >"$temp/call"
cat >"$temp/arguments" <<'JSON'
{"base":0,"word":2483027969,"pc":0,"dest":4,"write":8,"utf":4,"frame":131200,
 "descriptor":48,"data":46,"bytes":2,"start":0,"arg":2,"octets":[195,169]}
JSON
"$bin" --loan "$temp/arguments" "$temp/call" | jq -e '.returns and .end==2' >/dev/null
jq '.octets[1]=0' "$temp/arguments" >"$temp/changed"
"$bin" --loan "$temp/changed" "$temp/call" | jq -e '.returns==false' >/dev/null
for change in '.word=1' '.frame=120' '.arg=3' '.octets[0]=0' '.bytes=131200' '.start=1' '.dest=8'; do
    jq "$change" "$temp/arguments" >"$temp/changed"
    raw_refusal --loan "$temp/changed" "$temp/call"
done
jq '.write=4 | .utf=8 | .arg=1 | .initialized=true | .text=64 | .used=2 | .output=true' \
    "$temp/arguments" >"$temp/owned"
"$bin" --loan "$temp/owned" "$temp/call" | jq -e '.used==2 and .layout==1 and .text_bytes==65544' >/dev/null
for change in '.text=65657' '.initialized=false' '.output=false' '.used=3' '.octets[1]=0'; do
    jq "$change" "$temp/owned" >"$temp/changed"
    raw_refusal --loan "$temp/changed" "$temp/call"
done

# The independent observer must report all three expected reasons and
# reach the validator after the fourth edit.
head -1 "$temp/candidate" | jq '{report:.,addr:0,offset:0}' >"$temp/checked"
dd if=/dev/zero of="$temp/image" bs=42000 count=1 2>/dev/null
write_word() {
    printf '%b' "$2" | dd of="$temp/image" bs=1 seek="$1" conv=notrunc 2>/dev/null
}
write_word 41496 '\342\377\237\122'
write_word 41540 '\102\000\200\122'
write_word 41688 '\343\003\001\221'
write_word 38312 '\210\000\000\124'
"$bin" --edits "$temp/checked" "$temp/image" >"$temp/edits"
jq --slurpfile edits "$temp/edits" '.visited=1 | .diagnostics=($edits[0][0:3] | map(.reason))' "$temp/checked" >"$temp/results"
"$bin" --final "$temp/results" "$temp/image" "$temp/candidate" |
    jq -e '(.controls | map(.pc))==[41496,41540,41688,38312]' >/dev/null
for change in '.visited=0' '.diagnostics[0]="different error"' '.addr=4' '.report.sites[1].pc=0'; do
    jq "$change" "$temp/results" >"$temp/changed"
    raw_refusal --final "$temp/changed" "$temp/image" "$temp/candidate"
done
echo 'Checked the closed Text ABI, raw calls, private stack and machine controls.'

if [ "${TEXT_LOANS_CHECK_LEAN:-0}" = 1 ]; then
    tail -n +2 "$temp/candidate" > "$temp/TextFixtureDomains.lean"
    jq '.sites[0].returns = false' "$here/fixture.json" > "$temp/change"
    project "$temp/change" > "$temp/changed"
    tail -n +2 "$temp/changed" > "$temp/Changed.lean"
    cd "$here/../../../lean"
    export LEAN_PATH="$temp"
    mkdir "$temp/Makoto"
    cp Makoto/NativeLoops.lean Makoto/Utf8.lean "$temp/Makoto/"
    cp "$here/../../Flow.lean" "$here/../../TextCopy.lean" "$here/../../TextObject.lean" "$temp/"
    for name in Makoto/NativeLoops Makoto/Utf8 Flow TextCopy TextObject TextFixtureDomains; do
        lean -j1 -DwarningAsError=true -R "$temp" -o "$temp/$name.olean" "$temp/$name.lean"
        leanchecker "$(printf '%s' "$name" | tr '/' '.')"
    done
    if lean -j1 -DwarningAsError=true -R "$temp" "$temp/Changed.lean" >"$temp/log" 2>&1; then
        echo 'Accepted a changed UTF-8 verdict' >&2
        exit 1
    fi
    grep -q 'error:' "$temp/log"
    echo 'Replayed the five call sites and rejected a changed UTF-8 verdict'
fi
