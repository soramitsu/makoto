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
