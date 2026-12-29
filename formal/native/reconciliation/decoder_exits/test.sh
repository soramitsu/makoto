#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    checker=$temp/target/debug/decoder_exits
else
    checker=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$temp"
settings="$here/../inner_events/events.json"
input="$here/cases.json"
support="$here/support.c.in"
template="$here/ReturnRows.lean.in"
reject() {
    if "$checker" "$@" > output 2> error || [ -s output ]; then
        echo "Unexpected acceptance of $1" >&2
        exit 1
    fi
    grep -qx 'invalid decoder exits' error
}
matches() {
    test "$(shasum -a 256 "$1" | cut -d' ' -f1)" = "$2"
}
# The reference includes each dropped local on both the exception
# construction edge and the transfer after a pending check.
jq -c '.[0] | map(.[6])' "$input" > lines
"$checker" transfers lines > rows
matches rows d46e8e7b7112ee90a7d9ced3503480fb66236cefd55476e3be3e824fb9e63818
"$checker" earlier lines > throws
jq -c 'map(.[:2])' rows > expected
cmp throws expected
"$checker" batch "$input" "$settings" "$support" > observations
jq -Sc . observations > ordered
matches ordered 740291ba21897f83235f124166ef3b7623b059ee7ee82432f77ca6f5dd830309
reject audit "$input" "$settings" "$support"
for edit in '.[0][2]="int zres;"' '.[0][5]="CREATE(zexception)(&zbad);"' \
            '.[0][8]="have_exception = false;"' '.[0][10]="KILL(zexception)(&zy);"' \
            '.[0][12]="goto end_function_1;"' '.[0][21]="if (false) {"' \
            '.[0][18]="goto end_block_exception_2;"' '.[0][24]="goto finish_match_3;"' \
            '.[0][26]="zret = zother;"' '.[0][28]="return zres;"' \
            '.[0][31]="return zret;"' '.[0]+=["finish_match_2: ;"]' \
            '.[0][16]="finish_match_3: ;" | .[0][24]="goto finish_match_3;"'; do
    jq -c "$edit" lines > changed
    reject transfers changed
done
for edit in '.[0][0][6][17]="if (false) {"' '.[0][0][2]+=1' '.[0][0][3][0]+="x"' '.[0][0][4][0][0][0]="See"' \
            '.[0][0][4][2][0][1]="execute_other()"' '.[0][0][5]|=sub("3.16-3.17";"3.17-3.18")' \
            '.[0][0][6][9]|=sub("src/cases";"src/bad")' '.[0][0][6][16]="zres = zOther(UNIT);"' \
            '.[1][0][2]=9999' '.[1]+=[.[1][0]]' '.[0][1][0]=.[0][0][0]'; do
    jq -c "$edit" "$input" > changed
    reject batch changed "$settings" "$support"
done
sed 's/release(UNIT)/(*proc)(UNIT)/' "$support" > indirect
reject batch "$input" "$settings" indirect
sed 's/release(UNIT)/have_exception/' "$support" > pending
reject batch "$input" "$settings" pending
# A false FP16 edge and an impossible wide INS arm may only erase
# the specific alternatives recorded by the event reader.
jq -cn --slurpfile settings "$settings" '
    [["d",[[["Undefined",""],[["HaveFP16Ext()",1,false]],0]]],
     [$settings[0][0], [range(17) | [["call","execute_safe()"],
        (if .==15 then [[["esize","128"],3,true]] else [] end),.]]]]' > guards
"$checker" flags guards "$settings" > flags
jq -e '.[0]==[true] and .[1][15] and ([.[1][] | select(.)] | length)==1' flags >/dev/null
for edit in '.[0][1][0][0][0]="See"' '.[1][1][15][1][0][2]=false'; do
    jq -c "$edit" guards > changed
    reject flags changed "$settings"
done

# Interleaved calls share summaries. An unchecked call resolves to
# the ordinal in the sorted graph, regardless of its input order.
jq -cn '
    def key: "fn"+(("00"+tostring)[-3:]);
    [(reduce range(871;-1;-1) as $i ({}; .[($i|key)]=[(($i+1)%872|key),(0|key)])),
     [range(11235) | [(.%260|key)] + (if .<398 then [["skip","join"],null]
                                          else [["copy","drop"],["join"]] end)]]' > paths
"$checker" render paths "$template" > module
matches module 033212eb08b8e7ade0ed72c2bcc849f35e11551da8d20d6c50d05577c378c42b
for edit in '.[0].fn000=["absent"]' '.[1][0][0]="absent"' '.[1][1][1]=["unknown"]'; do
    jq -c "$edit" paths > changed
    reject render changed "$template"
done
echo "Checked pending exits, erased arms and 11,235 call sites with 261 summaries."
