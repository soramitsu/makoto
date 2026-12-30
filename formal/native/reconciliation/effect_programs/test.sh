#!/bin/sh
set -eu

here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    bin=$temp/target/debug/effect_programs
else
    bin=$1
fi
cd "$temp"
reject() {
    if "$bin" "$@" >out 2>err || [ -s out ]; then
        echo "Unexpected acceptance of $*" >&2
        exit 1
    fi
    grep -q 'invalid effect program' err
}
matches() {
    test "$(shasum -a 256 "$1" | cut -d' ' -f1)" = "$2"
}
jq -cn --slurpfile cases "$here/samples.json" '
    [range(2509) as $i |
        ($cases[0][$i%5]) as $v |
        ["T"+($i|tostring), (if $i==100 or $i==101 then [$cases[0][1],[]] else [$v,$v] end)]]
    | sort_by(.[0])' > programs
# Three classes of parameter lists, with a total of 806 distinct patterns.
jq -cn '[range(2509) as $i |
    (if $i<1642 then 6 else 5 end) as $n |
    (if $i<1507 then 19 else 18 end) as $length |
    (if $i<1507 then $i%646 elif $i<1642 then $i-1507 else $i%25 end) as $k |
    ["T"+($i|tostring),[range($n)|["p",.,"int","word"]],
        [["call",0,"op",[range($length) as $j |
          ["arg", (if $j<$n then $j else (($k/pow($n;$j-$n)|floor)%$n) end)]]]]]]
    | sort_by(.[0])' > bindings
# Hash the complete primitive tables, counts, ordered labels and Lean text.
# These digests were obtained with the original independent Python readers.
"$bin" programs programs "$here/Programs.lean.in" > actual
matches actual 0ecd39c28e8a6b863d2f4a0e16c85cef7af3d0282de3113b7a6fc1938987865e
"$bin" bindings bindings "$here/Bindings.lean.in" > actual
matches actual b3183d6a8e60aededd3deaf76f3bb9de3492ce0265f961d0a4a0f0f182364075
"$bin" search "$here/search.json" > actual
matches actual 36252e475f21c61dde24470531ccf147ae5a36bfff4718914a26d3c57bc3f1c8
# The PNEXT theorem numbers the isolated loop before the full program.
tail -n +4 actual > expressions
grep -E '^def e[0-9]+ : Expr := ' "$here/../EffectSearch.lean" | cmp - expressions
for edit in '.[4][4]=0' '.[4][7]=[]' '.[4]=["cutoff"]'; do
    jq -c "$edit" "$here/search.json" > bad
    reject search bad
done
for stmt in '["wat"]' '["loop",0,0,1,0,[],[],[]]' '["loop",0,0,1,1,[1],[],[]]' '["throw",[0,1]]'; do
    printf '[["x",[[%s],[]]]]\n' "$stmt" > bad
    reject programs bad "$here/Programs.lean.in"
done
for edit in 'del(.[0])' '.[0][2]=[]' '.[0][2]+=[["arg",9]]' '.[0][2]+=[["arg",0]]' \
    '.[0][1][0][3]="ptr"' '.[0][0]=.[1][0]'; do
    jq -c "$edit" bindings > bad
    reject bindings bad "$here/Bindings.lean.in"
done
echo "Matched PNEXT, 2,509 targets, 46,669 uses and 33,300 transpositions"

# The checked plan carries the historical loop text, labels and mutations.
# Synthetic surrounding statements isolate each admission check.
plan=$here/pnext.json
theorem=$here/../EffectSearch.lean
"$bin" search-bind "$plan" "$here/search.json" "$theorem" > actual
jq -cj '.table' "$plan" > table
cmp actual table
for edit in 's/def e36/def e35/' 's/loop 0 true/loop 1 true/' \
            's/action 6 /action 7 /' 's/seq emitted/seq .skip/'; do
    sed "$edit" "$theorem" > bad
    reject search-bind "$plan" "$here/search.json" bad
done
sed 's/while next/while index/' "$plan" > changed
reject search-bind changed "$here/search.json" "$theorem"

jq -r '.sailLoop, .mutations[3:6][][1]' "$plan" > sail
jq -r '.cLoop, .mutations[10:13][][1]' "$plan" > c
jq -cn '[range(0;9)|[]] | .[8]=["while"]' > source
jq -cn '[range(0;79)|[]] |
    .[3]=["if",["var","have_exception"],[["goto","end_block_exception_96370"]],[]] |
    .[60]=["label","while_96365"] | .[61]=["goto","wend_96366"] |
    .[62]=["goto","while_96365"] | .[63]=["goto","finish_match_1"] |
    .[74]=["label","wend_96366"] | .[77]=["label","end_block_exception_96370"] |
    .[78]=["return",["var","UNIT"]]' > block
"$bin" search-sail "$plan" source sail > /dev/null
"$bin" search-c "$plan" block c > /dev/null
"$bin" search-edits "$plan" sail c > changes
jq -e 'length==13' changes > /dev/null
jq -r '.[0]' changes > modified
reject search-sail "$plan" source modified
jq -r '.[6]' changes > modified
reject search-c "$plan" block modified
cat sail sail > modified
reject search-edits "$plan" modified c
jq -c '.[0]=["while"]' source > bad
reject search-sail "$plan" bad sail
for edit in '.[3][1][1]="false"' '.[61]=[]' '.[60][1]="loop"' '.[74][1]="end"' \
            '.[63][1]="end"' '.[77]=[]' '.[78][1][1]="wrong"'; do
    jq -c "$edit" block > bad
    reject search-c "$plan" bad c
done

jq -c '{finite,parameters}' "$plan" > sig
"$bin" search-driver "$plan" sig > driver
jq -e '(.domain.d|length)==16 and .domain.d==.domain.g and
    .parameters==[["VL","zVL"],["d","zdn"],["esize","zesizze"],["g","zv"]]' driver > /dev/null
jq -c --rawfile sail sail --rawfile c c --slurpfile sig sig '
    . as $p | [[["other","meanwhile","labelwhile_2:"],[.target,$sail,$c]], $sig[0],
    ([range(4749)|["id",0,"other"]]+[range(5)|[$p.decoder,.,$p.target]]), .calls]' "$plan" > inputs
"$bin" search-inventory "$plan" inputs > selected
jq -e 'length==5 and .[0][0]==4749 and .[4][0]==4753' selected > /dev/null
for edit in '.[0][0][1]="while"' '.[0][0][2]="while_2:"' '.[0] |= .[:1]' \
            '.[1].finite.VL[1]=128' '.[1].parameters[0][1]="other"' \
            '.[2][1]=.[2][4753]' '.[2][4749][1]=1' '.[2][4753][0]="wrong"' \
            '.[3][0][1][1]="zv"' '.[3][1][2][0]="name"'; do
    jq -c "$edit" inputs > bad
    reject search-inventory "$plan" bad
done
echo 'Checked the PNEXT domain, five calls, both loops, 37 expressions and 26 refusals.'
