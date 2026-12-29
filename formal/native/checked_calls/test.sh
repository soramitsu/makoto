#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/checked_calls
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
fixtures=$here/fixtures
cd "$tmp"
reject() {
    if "$bin" "$@" > invalid 2> log; then
        echo "unexpected acceptance of $*" >&2
        exit 1
    else
        test "$?" = 1
    fi
    test ! -s invalid && test -s log
}
digest() {
    shasum -a 256 < "$1" | cut -d ' ' -f 1
}

collection=$fixtures/collection.json
reader=$fixtures/reader-projection.json
"$bin" collection "$collection" > result
head -n 1 result | jq -e '(.rows|length)==8 and (.rows|add)==399 and (.wrappers|length)==2' >/dev/null
sed '1d' result > CollectionCases.lean
test "$(digest CollectionCases.lean)" = 94d2bc6019d8fc30b81c2d6e16532ff46d22b16be0e0d1b26e176bcaae262425
"$bin" project "$collection" "$reader" > projection
test "$(digest projection)" = fe8ca1bd3c89e7ed2c0e6f528251219fab7017b5118996eb9d2f09fe835156ff
for edit in '.digest=""' '.entries["payload::get_prefix"].base+=4' \
            '.entries["collections::open_map"].code[22]=0' \
            '.entries["collections::next_entry"].code[32]=0'; do
    jq -c "$edit" "$collection" > bad
    reject collection bad
done
for edit in '.open_map.axes[1]=[0]' '.next_entry.records|=.[1:]' \
            'del(.read_field)' '.get_span.records[0]=256'; do
    jq -c "$edit" "$reader" > bad
    reject project "$collection" bad
done

spans=$fixtures/spans.json
model=$here/../SpanCalls.lean.inc
"$bin" bind "$spans" | jq -e '.["encoder::advance"]==64' >/dev/null
"$bin" spans "$spans" "$model" > result
sed '1d' result > SpanCallCandidate.lean
test "$(digest SpanCallCandidate.lean)" = fdb4431d1ac6b39d4e9c64f70ac0265f6cac562db4a8f55b4ad2f8d78a3748be
jq -c --slurpfile row "$fixtures/read-string.json" '.entries["payload::read_string"]=$row[0]' "$spans" > linked
reject spans linked "$model"
"$bin" span-project linked "$model" "$fixtures/string-projection.json" > projected
sed '1d' projected | cmp - SpanCallCandidate.lean
for edit in '.[0][0][0]=1' '.[0]|=.[1:]' '.[1][1]=0'; do
    jq -c "$edit" "$fixtures/string-projection.json" > bad
    reject span-project linked "$model" bad
done
for edit in '.digest=""' '.secondary=""' '.entries["encoder::write_option"].code[34]=0' \
            '.entries["payload::put_span"].base+=4' '.entries["simdutf8::valid_utf8"].base+=4'; do
    jq -c "$edit" "$spans" > bad
    reject spans bad "$model"
done
test "$("$bin" put-span "$fixtures/put-span.json")" = 74
for edit in '.target+=4' '.memcpy=[]' '.code[0]=0' '.code[84]=0' '.code|=.[0:-1]'; do
    jq -c "$edit" "$fixtures/put-span.json" > bad
    reject put-span bad
done

# Every captured call carries all the argument origins. A failed replay
# may expose earlier observations for the separate loan diagnostic.
writers=$fixtures/writers.json
for pair in write_string:6 write_option:3 write_array:3 write_wide:3 write_text:3 finish_field:3 seal:4; do
    jq -c --arg name "${pair%:*}" '.[$name]' "$writers" > packet
    "$bin" loans packet | jq -e --arg count "${pair#*:}" '.[2] and (.[0]|length)==($count|tonumber)' >/dev/null
    jq -c '.code[0]=0' packet > bad
    "$bin" loans bad | jq -e '.[2]==false' >/dev/null
    jq -c '.axes[0]=[2,1,0]' packet > bad
    reject loans bad
done
# Change the actual add x1,x20,#1 to #2. This must fail before a call
# event exists, preserving the reason required by the forward controls.
jq -c '.write_option|.code[23]+=1024' "$writers" > bad
reject loans bad
grep -Fx 'unsafe tagged cursor advance' log >/dev/null
jq -c '.write_option|.args=[.axes|combinations]' "$writers" > packet
"$bin" tags packet | jq -e '.[2] and (.[0]|length)==288 and
    ([.[0][][]]|group_by(.)|map([.[0],length]))==[[16852,12],[16920,12]]' >/dev/null
jq -c '.args|=reverse' packet > bad
reject tags bad
jq -c '.finish_field|.args=[.axes|combinations]' "$writers" > packet
"$bin" control packet > observed
"$bin" rows packet | cmp - observed
jq -c '.args|=reverse' packet > bad
reject control bad
reject collection "$collection" extra
echo 'Checked collection, span, marker, array and loan replays passed'
