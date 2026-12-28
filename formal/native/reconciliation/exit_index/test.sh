#!/bin/sh
set -eu

here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    bin=$temp/target/debug/exit_index
else
    bin=$1
fi
cd "$temp"
reject() {
    if "$bin" "$@" >out 2>err || [ -s out ]; then
        echo "Unexpected acceptance of $*" >&2
        exit 1
    fi
    grep -q 'invalid return index' err
}
matches() {
    test "$(shasum -a 256 "$1" | cut -d' ' -f1)" = "$2"
}
# Expected file hashes come from the independent Python drivers.
jq -cn '[range(872)|"fn"+(("00"+tostring)[-3:])]' > names
jq -cn --slurpfile names names '
    [range(3909) as $d | ["d\($d)",[range($d;11235;3909) |
        [$names[0][.%260]] + (if .<398 then [["skip","join"],null]
                             else [["copy","drop"],["join"]] end)]]]' > groups
jq -cn --slurpfile names names '
    [range(11235)|["d\(.%3909)",(./3909|floor),$names[0][.%260]]]' > labels
template="$here/ExitIndex.lean.in"
"$bin" names groups labels "$template" > source
matches source d92ebf24637e3386497a7b5c4e36e30cff7ecb83692dafd91098e9007e21dfa1
for edit in 'del(.[0])' '.[0][0]="missing"' '.[1][1]=1' '.[0][2]="changed"'; do
    jq -c "$edit" labels > bad
    reject names groups bad "$template"
done
for edit in '.[0][0]=.[1][0]' 'del(.[0][1][1])' '.[0][1][0][2]=[]' \
            '.[0][1][0][1]=["copy"]' '.[0][1][0][1]=["bogus"]'; do
    jq -c "$edit" groups > bad
    reject names bad labels "$template"
done
for edit in 'del(.[0])' '.[0]=.[1]' 'reverse'; do
    jq -c "$edit" names > bad
    reject bad groups labels "$template"
done
echo 'Matched all 11,235 exit tickets and rejected altered callers, returns and support indices.'
