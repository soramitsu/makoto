#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin="$work/target/debug/image_controls"
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
cat > names <<'NAMES'
payload::get_span
collections::next_entry
simdutf8::valid_utf8
literal::prefix_crc
literal::format
collections::empty_and_multi_element_sequences
collections::map_entry_boundaries
literal::literal_roundtrip_and_capacity
literal::literal_spelling_and_invalid_text
text::owns_validated_bytes_and_preserves_failures
NAMES
jq -Rn '{fns: [inputs | split("::") | {module:.[0],name:.[1]}],
         entries:[range(10) | [.,(4096+192*.),(192*.),192]]}' < names > index
dd if=/dev/zero of=image bs=192 count=10 2>/dev/null
"$bin" identities index image > observations
digest=$(head -c 192 image | shasum -a 256 | cut -d' ' -f1)
jq -e --arg d "$digest" '
    length==8 and (.[0].first | length==5 and all(.machine_sha256==$d and .bytes==192)) and
    .[0].first[1].requires_entries==["payload::get_span"] and
    .[0].corroboration==[{"name":"payload::get_span"}] and
    .[1][1].first[0].name=="collections::next_entry" and
    .[2][1].first[0].id == -1 and .[3][1].first[0].address==0 and
    .[4][1].first[0].bytes==1 and .[5][1].first[0].machine_sha256==("0"*64) and
    .[6][1].first[0].requires_entries==["payload::put_span"] and
    .[7][1].first[2].requires_entries==["simdutf8::valid_utf8"]' observations >/dev/null
refuse() {
    rc=0
    "$bin" "$@" >out 2>err || rc=$?
    if [ "$rc" != 1 ] || [ -s out ] || [ ! -s err ]; then
        echo "expected ordinary refusal for $*" >&2
        exit 1
    fi
}
echo '{"collections::next_entry":["payload::get_span"],"literal::format":["literal::prefix_crc","simdutf8::valid_utf8"]}' > graph
[ "$("$bin" calls graph)" = ok ]
sed s/get_span/get_prefix/ graph > changed
refuse calls changed
sed 's/,"simdutf8::valid_utf8"//' graph > changed
refuse calls changed
"$bin" plan index > all
"$bin" literals index > two
jq -e '.edits|map(.id)==[5,6,7,8,9,9] and map(.text)==[false,false,false,false,true,true]' all >/dev/null
jq -e --slurpfile all all '.edits == $all[0].edits[2:4]' two >/dev/null
while read -r n id off bytes; do
    cp image expected
    printf '%s' "$bytes" | xxd -r -p | dd of=expected bs=1 seek=$((192*id+off)) conv=notrunc 2>/dev/null
    "$bin" edit index image "$n" > changed
    cmp expected changed
    refuse edit index changed "$n"
    grep -q 'ineffective mutation' err
    jq --argjson i "$id" --argjson off "$off" '.entries[$i][3]=$off' index > short
    refuse edit short image "$n"
done <<'EDITS'
0 5 48 e0030891
1 6 88 e8e30091
2 7 152 e40303aa
3 8 144 a80302d1
4 9 112 4a4101b1
5 9 144 1ffd0fb9
EDITS
refuse edit index image 6
jq '.fns[1]=.fns[0]' index > duplicate
refuse plan duplicate
jq '.entries+=.entries[0:1]' index > duplicate
refuse identities duplicate image
echo "checked seven identity changes, the call graph and six private caller edits"

# The exported table is not the start of its containing section.
cat > layout <<'JSON'
{"fns":[{"module":"text","name":"write"},{"module":"text","name":"copy"}],
 "entries":[[0,4096,64,192],[1,4352,256,192]],"base":[8192,448,64,8208]}
JSON
patch_word() {
    printf '%s' "$3" | xxd -r -p | dd of="$1" bs=1 seek="$2" conv=notrunc 2>/dev/null
}
while read -r i pos word worker; do
    cp image expected
    patch_word expected "$pos" "$word"
    "$bin" linkage layout image "$i" > packet
    head -1 packet | jq -e --arg check "$worker" --argjson n "$i" \
        '.check==$check and .id==1 and .pc==4352 and .last==($n==7)' >/dev/null
    tail -n +2 packet > got
    cmp expected got
done <<'LINKAGE'
0 472 0010000000000000 entries
1 448 0011000000000000 entries
2 4 07000001 entries
3 260 c0035fd6 flow
4 296 00001fd6 flow
5 404 ffffff97 flow
6 400 e20301aa copy
7 296 20011f8b copy
LINKAGE
jq '.base[2]=31' layout > short
refuse linkage short image 0
jq '.entries[1][3]=148' layout > short
refuse linkage short image 5

jq -n '{fns:[range(137)|{module:"fixture",name:tostring}],
        entries:[[33,4096,0,32],[84,4128,32,32],[136,4160,64,32]]}' > table
while read -r i id pos before after; do
    cp image anchored
    patch_word anchored "$pos" "$before"
    cp anchored expected
    patch_word expected "$pos" "$after"
    "$bin" closed table anchored "$i" > packet
    head -1 packet | jq -e --argjson id "$id" --argjson n "$i" \
        '.id==$id and .name==("fixture::"+($id|tostring)) and .last==($n==4)' >/dev/null
    tail -n +2 packet > got
    cmp expected got
    refuse closed table got "$i"
    grep -q 'subsection not found' err
done <<'CLOSED'
0 33 0 d4fcff97 d5fcff97
1 33 4 a80700d1 a88700d1
2 84 40 a1088052 c1088052
3 136 76 a0039d3c a0039e3c
4 136 80 e8830091 e8c30191
CLOSED
echo "checked eight linkage and copy edits and five anchored closed-call edits"

# Independent baseline from the previous product iterator. The digest includes
# each sorted descriptor, its newline and the complete private 512-byte/slot
# fixture. This covers all 17,760 argument tuples, even after early refusals.
cat > callers <<'NAMES'
collections::next_element
collections::next_entry
collections::open_entries
collections::open_map
collections::open_sequence
encoder::advance
encoder::begin_field
encoder::finish_field
encoder::seal
encoder::write_array
encoder::write_bool
encoder::write_bytes
encoder::write_field
encoder::write_option
encoder::write_result
encoder::write_signed
encoder::write_string
encoder::write_text
frame::seal_frame
payload::begin_field
payload::finish_field
payload::get_prefix
payload::get_span
payload::get_tagged
payload::put_prefix
payload::put_span
payload::put_tagged
payload::read_array
payload::read_option
payload::read_result
payload::read_string
payload::write_array
payload::write_bytes
payload::write_field
payload::write_option
payload::write_signed
payload::write_string
simdutf8::valid_utf8
text::write
NAMES
jq -Rn '{fns: [inputs | split("::") | {module:.[0], name:.[1]}]} |
   .entries = [range(.fns | length) | [., .*512, .*512, 512]]' callers > table
dd if=/dev/zero of=image bs=512 count="$(jq '.fns|length' table)" 2>/dev/null
i=0
while [ "$i" -lt 50 ]; do
    "$bin" callers table image "$i" > packet
    head -1 packet | jq -cSe --argjson i "$i" 'select(.last==($i==49))'
    tail -n +2 packet
    i=$((i+1))
done > packets
[ "$(shasum -a 256 packets | cut -d' ' -f1)" = e6a63af2abf6deb753caa95a1a0a4a71aa22464b6e8c3bd5094fcbddb5cc567a ]
refuse callers table image 50
refuse callers table image -1
jq '.entries += .entries' table > duplicate
refuse callers duplicate image 0
jq '(.fns|map(.name)|index("read_result")) as $i | .entries[$i][3]=48' table > short
refuse callers short image 21
jq '(.fns|map(.name)|index("read_option")) as $i | .entries[$i][3]=48' table > short
refuse callers short image 22
jq '(.fns|map(.name)|index("write")) as $i | del(.entries[$i])' table > missing
refuse callers missing image 0
echo "checked 50 caller images, targets and argument lists and refused invalid ranges"

# Four little-endian instructions per retained range. The first write_bool
# word is repeated on purpose to check the original first-match rule.
cat > routines <<'ROUTINES'
payload::fits 00000000000000000000000000000000
payload::write_bool 09692138096921380000000000000000
payload::read_bool 09a900a9000000000000000000000000
payload::read_char 83008052b7fdff97f44f43a900000000
payload::read_signed 0c1d40b3000000000000000000000000
payload::write_signed 7f8023eb000000000000000000000000
payload::read_word 4add78d3000000000000000000000000
encoder::start 09610039000000000000000000000000
payload::write_wide 026921f8000000000000000000000000
payload::read_wide 0da500a9000000000000000000000000
payload::read_tag 21547f4f000000000000000000000000
payload::write_tag 8a040094000000000000000000000000
frame::write_word 22010039000000000000000000000000
frame::read_word 2a0140b9000000000000000000000000
ROUTINES
cut -d' ' -f1 routines | jq -Rn '
    {fns:[inputs | split("::") | {module:.[0],name:.[1]}]} |
    .entries=[range(.fns|length) | [.,4096+16*.,16*.,16]]' > layout
cut -d' ' -f2 routines | xxd -r -p > raw
i=0
while [ "$i" -lt 21 ]; do
    "$bin" core layout raw "$i"
    i=$((i+1))
done > controls
# Reference hash covers the descriptor and the complete image for every
# case, including the unmodified machine bytes for the strict Core case.
[ "$(shasum -a 256 controls | cut -d' ' -f1)" = c463419507032a8959601228e298065121058539705248ee394b887d697eb761 ]
refuse core layout raw 21
refuse core layout raw -1
jq '.entries[0][3]=4' layout > short
refuse core short raw 1
jq '.entries[3][3]=4' layout > short
refuse core short raw 9
grep -q 'subsection not found in payload::read_char' err
echo "Checked 21 Core verifier inputs and refused missing or out-of-range instructions."
