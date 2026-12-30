#!/bin/sh
# Exercise packed register rows with real read-only paths. Each register
# row occupies 25 bytes. Change the constant, short and wide columns,
# including the last permitted input bit of a 16-byte initializer.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/crc-entry.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    tool="$tmp/target/debug/crc_schedule"
else
    test "$#" = 1
    tool=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
digest() { shasum -a 256 | cut -d ' ' -f1; }
reject() {
    if "$tool" "$@" > partial 2> err || [ -s partial ]; then
        echo "unexpected CRC entry acceptance $*" >&2
        exit 1
    fi
}
byte() { printf '%b' "$3" | dd of="$1" bs=1 seek="$2" conv=notrunc 2>/dev/null; }
xxd -r -p "$here/../link_marks/crc.hex" > helper
[ "$("$tool" digest helper)" = "$(digest <helper)" ]
reject digest missing
reject digest helper extra
dd if=/dev/zero of=forms bs=76800 count=1 2>/dev/null
byte forms 0 '\001'
byte forms 6383 '\002'
byte forms 4799 '\001'
byte forms 76798 '\001'
facts="$here/entry.json"
template="$here/../crc_read_entry.lean.inc"
"$tool" entry helper "$facts" "$template" forms > packet
head -n1 packet | jq -e --slurpfile f "$facts" '
    .paths==$f[0].paths and .unique_reached_words==154 and
    .mutations==[[0,1],[1,1],[2,1024],[4,32],[27,32],[28,1],[674,1],[113,1]]' >/dev/null
# Derived by the independent scalar printer.
test "$(tail -n+2 packet | digest)" = 18b20726744ff42e07050a30d612c4dfcb1a4c4e52fc6f2294aac1fa84ff3330
for index in 0 1 8 9 4799 76799; do
    cp forms changed
    byte changed "$index" '\002'
    reject entry helper "$facts" "$template" changed
done
dd if=forms of=short bs=1 count=76799 2>/dev/null
reject entry helper "$facts" "$template" short
cp helper changed
byte changed 0 '\000'
reject entry changed "$facts" "$template" forms
reject entry helper "$facts" helper forms
for change in 's/"short0"/"lost"/' 's/\[0,1,2,3/[0,1,1,3/' 's/\[0,1,2,3/[0,1,2,675/'; do
    sed "$change" "$facts" > damaged
    reject entry helper damaged "$template" forms
done
# Exercise the image, frame, schedule and lane receipt links separately.
printf 'image' > image
profiles="$here/contracts.json"
jq -n --arg i "$(digest < image)" --arg d "$(digest < helper)" '
    {phase:"entry",frame:{image_sha256:$i},frame_pin:("1"*64),
     prior:{image_sha256:$i,helper_sha256:$d,frame_receipt_sha256:("1"*64),schedule_receipt_sha256:("3"*64)},
     prior_pin:("2"*64),schedule:{image_sha256:$i,helper_sha256:$d},schedule_pin:("3"*64)}' > bind
"$tool" bind helper bind "$profiles" image > report
jq -e '.theorem=="Norito.Release.CrcReadEntry.fromCall" and
       .frame_receipt_sha256==("1"*64) and .lane_receipt_sha256==("2"*64)' report >/dev/null
for edit in '.frame.image_sha256="bad"' '.prior.image_sha256="bad"' '.prior.helper_sha256="bad"' \
            '.schedule.image_sha256="bad"' '.schedule.helper_sha256="bad"' \
            '.prior.frame_receipt_sha256="bad"' '.prior.schedule_receipt_sha256="bad"'; do
    jq "$edit" bind > damaged
    reject bind helper damaged "$profiles" image
    grep -q 'different' err
done
echo 'Matched 32 read-only traces, eight controls and 19 refusals.'

# The full projection must reuse the exact independently observed scalar paths.
jq -cn --slurpfile facts "$facts" '{phase:"entry",trace:$facts[0]}' >entry-view
"$tool" projections helper entry-view forms image "$here/.." >emission
jq -jer '.modules[0][2]' emission >projected
tail -n+2 packet >expected
cmp expected projected
# Use the combined reader output and verify the comparison applied to
# each changed prologue whose scalar trace remains accepted.
jq -c . "$facts" >combined
cat forms >>combined
echo '{"start":41784}' >entrypoint
jq -nc '[[48264,("00"*2048)]]' >constants
table_hash=$(dd if=/dev/zero bs=2048 count=1 2>/dev/null | digest)
[ "$("$tool" table-digest constants)" = "$table_hash" ]
jq '.[0][0]+=4' constants >moved
[ "$("$tool" table-digest moved)" = "$table_hash" ]
for edit in '.[0][1]+="00"' '.[0][1]=("0g"*2048)' '.+.'; do
    jq "$edit" constants >wrong-table
    reject table-digest wrong-table
done
: >caller
"$tool" linked helper entry combined constants "$here/.." caller entrypoint > linked-entry
cmp emission linked-entry
reject changed emission linked-entry
jq '.detail.unique_reached_words=0' linked-entry >alternate
reject changed emission alternate
for change in '.modules[0][2]+=" "' '.detail.paths={}'; do
    jq "$change" linked-entry >alternate
    "$tool" changed emission alternate >/dev/null
done
reject linked helper entry forms constants "$here/.." caller entrypoint
reject linked helper entry combined image "$here/.." caller entrypoint
echo 'Matched the linked read entry. Refused unchanged projections and malformed trace and table inputs.'
head -n1 packet | jq -c '.mutations[]' >edits
while read -r row; do
    printf '%s' "$row" >request
    "$tool" edit helper request >altered
    if cmp -s helper altered; then echo 'CRC edit did not change a word' >&2; exit 1; fi
done <edits
for bad in '[0,0]' '[0,4294967296]' '[984,1]'; do
    echo "$bad" >request
    reject edit helper request
done

# A positive packaging changes only the observed image identity in this
# receipt test. The image checker separately verifies the actual dyld bytes.
jq -n --arg i "$(digest <image)" --arg h "$(digest <helper)" '
    {frame:("1"*64),prepared:("2"*64),assignment:("3"*64),caller:("4"*64),
     lane:("5"*64),entry:("6"*64),wide:("7"*64),suffix:("8"*64)} as $pins |
    {pc:4096,target:4104,bl:2483027970} as $call |
    {image_sha256:$i,frame_receipt_sha256:$pins.frame} as $frame |
    ($frame+{helper_sha256:$h}) as $helper |
    {pins:$pins, reference:$i, core:("a"*64), table:("b"*64), call:$call, target:4104, packaging:null,
     prepared:$frame, frame:{image_sha256:$i},
     assignment:{image_sha256:$i,frame_imports_sha256:$pins.frame,prepared_receipt_sha256:$pins.prepared},
     caller:($frame+{call:$call,prepared_receipt_sha256:$pins.prepared,signed:{checked_core_sha256:("a"*64)}}),
     lane:$helper, entry:($helper+{lane_receipt_sha256:$pins.lane}), wide:($helper+{tail_receipt_sha256:$pins.lane}),
     suffix:($helper+{lane_receipt_sha256:$pins.lane,entry_receipt_sha256:$pins.entry,crc_table_sha256:("b"*64)})}' >machine
model="$here/../prepared_crc_machine.lean.inc"
"$tool" machine helper machine "$model" image >joined
head -n1 joined | jq -e '.helper=="Norito.Release.CrcFullRead.fromCall" and (.receipts|length)==8' >/dev/null
grep -Fq 'def callWord : Nat := 2483027970' joined
grep -Fq 'def callPC : Nat := 4096' joined
grep -Fq 'def targetPC : Nat := 4104' joined
for edit in '.core="other"' '.entry.image_sha256="other"' '.caller.call.target=42' \
            '.call.bl=0 | .caller.call.bl=0' '.call.pc+=4 | .caller.call.pc+=4' \
            '.wide.helper_sha256="other"' '.assignment.prepared_receipt_sha256="other"' \
            '.suffix.crc_table_sha256="other"' '.suffix.entry_receipt_sha256="other"' \
            '.wide.tail_receipt_sha256="other"' '.prepared.frame_receipt_sha256="other"' \
            'del(.pins.assignment)' '.pins.caller=("g"*64)'; do
    jq -c "$edit" machine >changed
    reject machine helper changed "$model" image
done
echo 'packaged' >packaged
jq -c --arg id "$(digest <packaged)" '
    .packaging={image_sha256:$id,reference_image_sha256:.reference,uuid:"test"} | .comparison=("9"*64)' machine >loader
"$tool" machine helper loader "$model" packaged >joined
head -n1 joined | jq -e '.packaging.uuid=="test" and .packaging.image_comparison_sha256==("9"*64)' >/dev/null
reject machine helper loader "$model" image
jq '.packaging.reference_image_sha256="other"' loader >changed
reject machine helper changed "$model" packaged

# Only the four freshly compiled endpoints may be absent from the bound
# inputs. The independent module reader compares both returned maps.
jq -n '
    {PreparedCrcCall:1,CrcReadEntry:2,CrcWideResult:3,CrcReadSuffix:4,PreparedAssign:5,PreparedFrame:6} as $bound |
    {phase:"machine", bound:$bound,
     compiled:($bound+{PreparedCrcReturn:7,CrcReadObservations:8,CrcFullRead:9,PreparedCrcMachine:10})}' >modules
"$tool" imports modules >maps
jq -e '.[0]==.[1] and (.[0]|length)==6' maps >/dev/null
for change in 'del(.compiled.PreparedFrame)' 'del(.compiled.CrcFullRead)' 'del(.bound.PreparedAssign)' \
              '.compiled.Other=0'; do
    jq -c "$change" modules >changed
    reject imports changed
done
jq -c '.compiled.PreparedCrcCall=7' modules >changed
reject imports changed
echo 'Checked the scalar module, eight edits, composed call and loader receipts, imports and 25 rejections.'
