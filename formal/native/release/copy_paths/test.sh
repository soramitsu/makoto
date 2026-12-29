#!/bin/sh
# Frozen observations and separate symbolic proofs from the linked library.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    bin=$temp/target/debug/copy_paths
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$temp"
fixture=$here/fixture

digest() {
    shasum -a 256 < "$1" | cut -d ' ' -f 1
}

progress() {
    "$bin" progress "$1" payload text "$fixture/payload.lean.inc" "$fixture/text.lean.inc" "$here/walk.lean.inc"
}

slots() {
    "$bin" slots "$1" payload text assign "$here/assign.lean.inc"
}

assignment() {
    "$bin" assign "$1" body "$here/../text_assign_progress.lean.inc" "$here/assignment_audit.lean.inc"
}

reject() {
    if "$1" changed > out 2> error || [ -s out ]; then
        echo "Unexpected acceptance of $1 edit" >&2
        exit 1
    fi
    grep -qx 'invalid copy observations, store reachability or handoff' error
}

for name in payload text assign; do xxd -r -p "$fixture/$name.hex" > "$name"; done
progress "$fixture/observations.json" > progress.json
slots "$fixture/observations.json" > slots.json
test "$(digest progress.json)" = 1800dc9052bca3567fd81063857bf110067f3ae6f23b32803f8e2de7730464bc
test "$(digest slots.json)" = 15e9ec7ec47cfb12c18ae32244c9437ac9104d9d4c23e863f909c06a65a5648f
for name in payload text; do
    if [ "$name" = payload ]; then store=15; else store=31; fi
    for row in 0 1; do
        jq --arg name "$name" --argjson row "$row" \
            '.[$name].rows[$row][4] = []' "$fixture/observations.json" > changed
        reject progress
        jq --arg name "$name" --argjson row "$row" --argjson store "$store" \
            '.[$name].rows[$row][2] |= ((. + [$store]) | sort)' "$fixture/observations.json" > changed
        reject slots
    done
done
jq '.assign.seen[1]=5' "$fixture/observations.json" > changed
reject slots
echo 'Matched the copy walks, slot proofs and receipts, rejected eight changed paths and one unaligned observation'

xxd -r -p "$fixture/assignment-progress.hex" > body
assignment "$fixture/assignment-progress.json" > assignment.json
test "$(digest assignment.json)" = d72a07533d64853f42617021989b4d7e83647970f4b43b91e1ed4d37c91c2c5a
for edit in '.validator += 4' '.imports = []' '.bound = "0"' '.image_sha256 = ("x"*64)' '.pc += 1'; do
    jq "$edit" "$fixture/assignment-progress.json" > changed
    reject assignment
done
cp "$fixture/assignment-progress.json" changed
for i in 0 8 18 19 20 23 28 86; do
    sed "$((i+1))s/.*/00000014/" "$fixture/assignment-progress.hex" | xxd -r -p > body
    reject assignment
done
echo 'Matched four Text assignment walks and rejected eight cycles and five altered observations'

# The ordinary image command regenerates all four sources. This isolated
# fixture uses small, distinct file contents for the receipt's other
# sources and inputs, and checks every digest separately.
memory() {
    "$bin" memory "$1" "$here/../memory_domains.lean.inc"
}
memory_receipt() {
    "$bin" memory-report "$fixture/memory.json" "$here/../memory_domains.lean.inc" \
        payload "$fixture/observations.json" MemoryDomains.lean "$fixture/assign.lean.inc" \
        "$fixture/text.lean.inc" "$fixture/payload.lean.inc" "$@"
}
memory "$fixture/memory.json" > MemoryDomains.lean
test "$(digest MemoryDomains.lean)" = 093094df4613aef24610f794774a8772804564e2809746ff4b39783106051729
memory_receipt > domains
jq -cS '[.sites,.assumptions]' domains > rows
test "$(digest rows)" = fd1e3ce36435b2ff6ff8eeab3c632cf73627c7b5fc1efe130f05b750c0bbc825
test "$(jq -r '.image_sha256' domains)" = "$(digest payload)"
test "$(jq -r '.core_sha256' domains)" = "$(digest "$fixture/observations.json")"
source_files() {
    printf '%s\n' MemoryDomains.lean "$fixture/assign.lean.inc" "$fixture/text.lean.inc" "$fixture/payload.lean.inc"
}
source_files | while IFS= read -r file; do digest "$file"; done > expected
jq -r '.proof_sources | .["MemoryDomains.lean"], .["field-overlap/LengthWriteCandidate.lean"],
    .["bulk-prefix/LengthWriteCandidate.lean"], .["full-slice/CopyCandidate.lean"]' domains > actual
cmp expected actual
memory_replay() {
    memory_receipt "$1" MemoryDomains.lean "$fixture/assign.lean.inc" "$fixture/text.lean.inc" archived
}
cp "$fixture/payload.lean.inc" archived
jq -S . domains > previous
memory_replay previous > regenerated
cmp domains regenerated
for edit in '.sites[0].pc+=4' '.sites[8].status="changed"' '.proof_sources={}' '.assumptions=[]'; do
    jq "$edit" domains > changed
    if memory_replay changed > out 2> error || [ -s out ]; then exit 1; fi
    grep -qx 'stale Darwin memory-domain report' error
done
printf '\n' >> archived
if memory_replay previous > out 2> error || [ -s out ]; then exit 1; fi
grep -qx 'changed recorded Darwin memory-domain proof' error

# Include wrong tags, length mismatch accesses, zero-length stores and
# missing residues, plus the two different units for traced visits.
for edit in '.[0][0][0]+=4' '.[0][1]=.[0][0]' '.[1]|=reverse' '.[1][0][3][1]|=map(select(.!=39))' \
    '.[1][1][3]+=[580]' '.[1][1][3]|=map(select(.!=392))' '.[1][2][2]|=.[0:600]' \
    '.[1][2][2]|=.[0:288]+"13000000"+.[296:]' '.[1][2][2]|=.[0:632]+"00000000"+.[640:]' \
    '.[1][3][3]=128' '.[1][3][2]|=.[0:40]+"080501cb"+.[48:]' '.[1][4][3][0][3][0][0]+=4' \
    '.[1][4][3][1][3][0][1]-=16' '.[1][4][3][2][3][0][2]+=1' '.[1][4][3][3][3][0][3]-=1' \
    '.[1][4][3][63][3]=[[2436,160,96,0]]' '.[1][6][3][0][3]=[[6196,272,65,127]]' \
    '.[1][6][3][1][0]=1' '.[1][6][3][129][1]=true' '.[1][6][3][258][2]=1' \
    '.[1][6][3]|=.[1:]' '.[1][7][2]|=.[0:1096]+"00000094"+.[1104:]'; do
    jq "$edit" "$fixture/memory.json" > changed
    reject memory
done
echo 'Matched twelve Darwin calls and rejected 22 changes to observations and five changed archives'

# Exercise the same partial lifts used for the prefix-slot and memory controls.
for spec in '2 false false 464 3a182d374a0ddd5597a63a2731902d9d032669f34bb2511edf291a830caab6f6' \
    '2 false true 464 b2a546ad3445c83c8f5fd1e15ede1c996ec8cf9ab28104f746437ffb271d5854' \
    '7 true false 548 aa5bdbb95014d6137f15c43c3daebb9036d8011b0e2bd0b7e0ee97799b666fe1' \
    '7 true true 548 edafaabab89ac77fad3ca5ca1060edc4caf3fb9b9f869aec9be1e659ac830dff'; do
    set -- $spec
    printf '[%s,%s,%d]' "$2" "$3" "$4" > args
    jq -r ".[1][$1][2]" "$fixture/memory.json" | xxd -r -p > routine
    "$bin" bulk args routine > walk
    test "$(digest walk)" = "$5"
done
printf '[64,32]' > args
jq -r '.[1][3][2]' "$fixture/memory.json" | xxd -r -p > routine
"$bin" clear args routine > goal
grep -Fqx "$(cat goal)" MemoryDomains.lean
printf '\010\005\001\313' | dd of=routine bs=1 seek=20 conv=notrunc 2>/dev/null
if "$bin" clear args routine > out 2> error || [ -s out ]; then exit 1; fi
grep -q 'unexpected instruction' error
jq '[128,6196,.[1][6][3]]' "$fixture/memory.json" > args
"$bin" finalize args > goal
while IFS= read -r line || [ -n "$line" ]; do grep -Fqx "$line" MemoryDomains.lean; done < goal
jq '.[2][1][3][0][2]+=1' args > changed
if "$bin" finalize changed > out 2> error || [ -s out ]; then exit 1; fi
grep -qx 'incorrect SHA padding bzero span' error
echo 'Matched four bulk walks and both padding controls'

if [ "${COPY_CHECK_LEAN:-0}" = 1 ]; then
    native=$(CDPATH='' cd -- "$here/../.." && pwd)
    lib=$(CDPATH='' cd -- "$native/../lean/.lake/build/lib/lean" && pwd)
    export LEAN_PATH="$temp:$lib"
    cp "$native/Flow.lean" "$native/TextCopy.lean" "$native/TextObject.lean" .
    cp "$here/../ControlBounds.lean.inc" ControlBounds.lean
    cp "$fixture/assign.lean.inc" TextObjectCandidate.lean
    jq -jr '.[2]' slots.json > AssignSlot.lean
    replay() {
        lean -j1 -DwarningAsError=true -o "$1.olean" "$1.lean"
        leanchecker "$1"
    }
    for module in MemoryDomains Flow ControlBounds TextCopy TextObject TextObjectCandidate AssignSlot; do replay "$module"; done
    for name in payload text; do
        if [ "$name" = payload ]; then index=0; else index=1; fi
        mkdir "$name-proof"
        cp "$fixture/$name.lean.inc" "$name-proof/CopyCandidate.lean"
        jq -jr ".[$index]" progress.json > "$name-proof/CopyProgress.lean"
        jq -jr ".[$index]" slots.json > "$name-proof/CopySlot.lean"
        (
            cd "$name-proof"
            export LEAN_PATH="$PWD:$temp:$lib"
            for module in CopyCandidate CopyProgress CopySlot; do replay "$module"; done
        )
    done
fi
