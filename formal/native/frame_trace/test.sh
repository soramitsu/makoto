#!/bin/sh
# Differential fixtures retained from the streaming image. A production
# run always regenerates the tables from the exact linked image and Core.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
native=$(CDPATH='' cd "$here/.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/frame-test.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd "$work" && pwd -P)
. "$native/release/literal_tools.sh"
case "$#" in
    0) machine=$(literal_build frame_trace) ;;
    1) machine=$(CDPATH='' cd -- "$(dirname "$1")" && pwd -P)/$(basename "$1") ;;
    *) echo "usage: test.sh [frame_trace]" >&2; exit 2 ;;
esac
cd "$work"
cp "$here"/test/*.json .
reject() {
    status=0
    "$machine" "$@" > partial 2> diagnostic || status=$?
    test "$status" -eq 1 && test ! -s partial && test -s diagnostic
}
while read -r mode table links paths count controls; do
    "$machine" "$mode" "$table.json" "$links.json" > packet
    jq -e --arg mode "$mode" --argjson paths "$paths" --argjson words "$count" --argjson edits "$controls" \
        '.[-1] | .name=="frame::"+$mode and .exhaustive_paths==$paths and .reachable_words==$words and .mutation_checks==$edits' packet >/dev/null
    if [ "$mode" = write_header ]; then
        jq -erj '.[0]' packet > plain.lean
        jq -erj '.[1]' packet > padded.lean
    else
        jq -erj '.[0]' packet > "$mode.lean"
    fi
    jq '.digest="other"' "$table.json" > changed
    reject "$mode" changed "$links.json"
    jq --arg mode "$mode" '.entries["frame::"+$mode].code[0]=0' "$table.json" > changed
    reject "$mode" changed "$links.json"
    jq --arg mode "$mode" '.entries["frame::"+$mode].base+=4' "$table.json" > changed
    reject "$mode" changed "$links.json"
done <<'MODES'
write_header header linkage null 85 6
seal_frame writer crc 6 81 5
write_frame writer crc 7 95 5
open_frame stream crc 35 83 6
MODES
reject inspect_header stream.json crc.json
reject write_header header.json crc.json
reject write_frame writer.json linkage.json
shasum -a 256 -c <<'DIGESTS'
6939d3634c632f566af77d5c0b4fcd5d49df26f06c549990b1681a0ac51d2ef0  open_frame.lean
e26d3b3e63151c19b3a845a2ed182122f97d850bab39cbe80b87b68adeb04d89  padded.lean
093e01d8db622182bcc439dd2d96a3ab97155f10ae5f032fb7c0b7b72d9ed5ec  plain.lean
5d2d04c64d0f73af2c526507c0c350ab15fa84e320dd580665758d1e6e91d3a9  seal_frame.lean
45e303cbaf014f92a072f72f65abbc763f34e1154f2b5f60fc8254af5786b395  write_frame.lean
DIGESTS

# Exercise the public loan claims and physical observations separately
# from their Lean printers. Keep the original SSA order in the packets.
while read -r mode table task; do
    "$machine" "$mode" "$table.json" crc.json "$task" > "$mode-$task"
done <<'CLAIMS'
seal_frame writer actions
write_frame writer actions
seal_frame writer refusal
write_frame writer refusal
seal_frame writer crc-goal
write_frame writer crc-goal
open_frame stream crc-goal
seal_frame writer crc-writer
open_frame stream crc-reader
open_frame stream open-result
open_frame stream open-calls
inspect_header_bounded bounded bounded
inspect_header_bounded bounded bounded-result
inspect_header_bounded bounded header-observed
write_frame writer frame-windows
CLAIMS
for shape in plain padded; do
    for task in header-slots header-written header-guards; do
        "$machine" write_header header.json linkage.json "$task" "$shape" > "$shape-$task"
    done
done
shasum -a 256 -c <<'OBSERVATIONS'
2eba9bf44787f15d9ca8a8f0e891974fdbc6620524cd9f8d636615f0b96c2483  inspect_header_bounded-bounded
0066d66d9623c4ed66b7958f8f30e17e28ce8e16246f18e35d57d9e6e04f4eab  inspect_header_bounded-bounded-result
18170d1b4dc5fd9e116916aa99ea1cfea869152bac85e9de7a12e7533cc9f563  inspect_header_bounded-header-observed
c9139b852ca55baa903fe7490d92dfb7b6103f5ed5dbcdd817e103c86f3449d7  open_frame-crc-goal
2d023c89342d29f7e2235a0a0c4927c955fae2b664d9e20b8a0e4e9eee079724  open_frame-crc-reader
1d0d681f735185c77b56665444b4433dfd00c00e8f89156af299cd82065c5d70  open_frame-open-calls
8a944f2b3efcb512007fc976119f0ce728e734852eb337f362dd63de8b0d9fcf  open_frame-open-result
804e4115ee5debad9d08b53b5e2689197f6b9bcbc7a6bf8d4fce4b4f223677e0  padded-header-guards
1ffd41434fab1ba7991823e3efa6363105c877d21c9925db1fe9d0e913822c35  padded-header-slots
70920aa5c1a7d56ba93eb5d5973f7c73e39414f6bbc12513dd00d53febb597db  padded-header-written
f0101544821f6f35f43e10bb6473803c71c34418c5ddcec889ac203054a77e12  plain-header-guards
66708b06eb4a0bf2b913773b9a0b00f152458ef1b135945fe5953cfcc4f76a97  plain-header-slots
e71ee7c2cb616136842988084e88cb664685a9bd424ddb45d5dcd02466810f18  plain-header-written
a5e7ba9bbd3396cebcf2253d7465698582e98f1eac964ceacd88af4ff95d88c1  seal_frame-actions
1243c311f8605d291efa79f7a60f850a2524007305b329354244b4401aad1406  seal_frame-crc-goal
53b84062df1ed54dea43d83cb7a32568144643928d7de7f64d0301f8f5779b17  seal_frame-crc-writer
f91a51b6d2743034b2eaed4cb8c872a4080967b492e945ed15713d044791e0b6  seal_frame-refusal
b983bf257001aa0c0a64707819bf1db87f9e2fef94bc4a53ca89e178d833adf8  write_frame-actions
047aff25709ab4857cf8b8cbc1f3717b9cd8f209ec1ac305b171bfaa68c261ee  write_frame-crc-goal
a2098bff824dacd44d36412fc38e4a69f00a2cd994b4e606b7e010a1b5c9774f  write_frame-frame-windows
081b32db3b07c1ef227d9036104a999f55d3a4d0ff737f0b067b20ecff6096b3  write_frame-refusal
OBSERVATIONS
reject write_header header.json linkage.json header-slots invalid
reject seal_frame writer.json crc.json crc-reader
reject write_frame writer.json crc.json crc-writer
reject open_frame stream.json crc.json actions
reject inspect_header_bounded bounded.json crc.json
jq '.raw_digest="other"' bounded.json > changed
reject inspect_header_bounded changed crc.json bounded
jq '.entries["frame::inspect_header_bounded"].code[125]=1409286403' bounded.json > changed
reject inspect_header_bounded changed crc.json bounded
reject inspect_header_bounded changed crc.json header-observed
jq '.entries["frame::open_frame"].code[57]=2483027969' stream.json > changed
reject open_frame changed crc.json crc-reader
reject open_frame changed crc.json crc-goal
jq '.entries["frame::seal_frame"].code[52]=335544321' writer.json > changed
reject seal_frame changed crc.json crc-goal
reject seal_frame changed crc.json actions

# Repeat every targeted public-call edit, each against the unedited body.
# The call inventory is in instruction order, which differs by writer.
while read -r mode table task edits; do
    jq -c --argjson edits "$edits" '.+{edits:$edits}' "$table.json" > changed
    "$machine" "$mode" changed crc.json "$task-controls" > "$mode-$task-edits"
    jq '.edits[1]=.edits[0]' changed > duplicate
    reject "$mode" duplicate crc.json "$task-controls"
    jq '.edits|=.[1:]' changed > partial-list
    reject "$mode" partial-list crc.json "$task-controls"
done <<'EDITS'
seal_frame writer writer [["source",17904,2333344033],["destination",17908,3531604000],["size",17912,2853438434],["branch",17916,335544321]]
open_frame stream reader [["read_mode",18776,3531604000],["input_offset",18772,2333541089],["input_length",18716,4181725154],["transfer",18780,2483027969],["stack",18552,3506553855]]
open_frame stream comparison [["positive",18784,3944022719],["empty",18828,3944022719]]
seal_frame writer missing [[1,52,335544321],[0,68,335544321],[2,72,335544321]]
write_frame writer missing [[0,46,335544321],[1,118,335544321],[2,122,335544321]]
EDITS
contract="header witness disagrees with its contract"
ordering="incorrect frame side effects or ordering"
jq -e --arg c "$contract" '.==[$c,$c,$c,$c]' seal_frame-writer-edits >/dev/null
jq -e --arg c "$contract" '.==[$c,$c]' open_frame-comparison-edits >/dev/null
jq -e --arg c "$contract" '.==[$c,$c,$c,"uncertified reader call","invalid nested header frame or indirect result slot"]' open_frame-reader-edits >/dev/null
while read -r mode table paths site index word reason; do
    "$machine" "$mode" "$table.json" crc.json crc-sites > sites
    jq -e --argjson n "$paths" --argjson addr "$site" --slurpfile claim "$mode-crc-goal" \
        '.==($claim[0]+[[$addr]]) and .[1]==$n' sites >/dev/null
    if [ "$mode" != open_frame ]; then
        jq -e --arg c "$contract" --arg o "$ordering" --argjson addr "$site" \
            '.crc=={pc:$addr,rejection:$c} and .write_header.rejection==$o and .write_word.rejection==$o' \
            "$mode-missing-edits" >/dev/null
    fi
    test "$("$machine" "$mode" "$table.json" crc.json crc-probe)" = null
    jq -c --arg name "frame::$mode" --argjson i "$index" --argjson w "$word" '.entries[$name].code[$i]=$w' "$table.json" > changed
    "$machine" "$mode" changed crc.json crc-probe > diagnostic
    jq -e --arg reason "$reason" '.==$reason' diagnostic >/dev/null
done <<'SITES'
seal_frame writer 6 17916 50 3531604000 unexpected CRC destination
write_frame writer 7 18504 117 2457862146 CRC span exceeds its source or destination
open_frame stream 35 18780 55 3407348449 CRC span exceeds its source or destination
SITES
