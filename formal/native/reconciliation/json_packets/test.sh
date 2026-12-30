#!/bin/sh
# Compare with documents in the form of Python's json.dumps(sort_keys=True,
# separators=(",",":")) followed by LF.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/json_packets
else
    bin=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
expect() {
    printf '%s\n' "$1" >want
    shift
    "$bin" "$@" >got
    cmp want got
}
reject() {
    if "$bin" "$@" >out 2>err || [ -s out ]; then
        echo "unexpected acceptance of $*" >&2
        exit 1
    fi
    test "$(cat err)" = 'invalid JSON packet'
}

printf ' {"b": [1, {"x~y": "\\u00e9", "s/t": null}], "a": 12345678901234567890}\n' >doc
printf 'h\303\251"\\\n\001' >text
printf '\377' >bytes
hash=$(shasum -a 256 text | cut -d' ' -f1)
expect '{"digest":"'"$hash"'","text":"h\u00e9\"\\\n\u0001","whole":{"a":12345678901234567890,"b":[1,{"s/t":null,"x~y":"\u00e9"}]}}' \
    build '{"whole":$2,"text":%1,"digest":#1}' text doc
expect '["$1 #2 %3 \"$1\"",1,null,"\u00e9",{"$1":1}]' \
    build '[ "$1 #2 %3 \"$1\"" , $1/b/0,$1/b/1/s~1t	,$1/b/1/x~0y
,{"$1":$1/b/0}]' doc
expect '["'"$(shasum -a 256 bytes | cut -d' ' -f1)"'"]' build '[#1]' bytes
expect '{"s/t":null,"x~y":"\u00e9"}' get doc /b/1
expect '{"a":12345678901234567890,"b":[1,{"s/t":null,"x~y":"\u00e9"}]}' get doc
printf '{"a":2,"c":{"x":1}}' >more
printf '{"c":{"y":[]}}' >last
expect '{"a":2,"b":[1,{"s/t":null,"x~y":"\u00e9"}],"c":{"y":[]}}' merge doc more last
expect '{"a":2,"c":{"x":1}}' merge more
"$bin" text doc '/b/1/x~0y' >got
printf '\303\251' | cmp - got

for template in '[$1' '[$1/c]' '[$1/b/2]' '[$1,$3]' '[$0]' '[$01]' '[$]' '[$1,$2' '{"a":$1,"a":$2}' '[$1]' '[$1 $2]' '"\'; do
    reject build "$template" doc doc
done
reject build '[%1]' bytes
reject build '[$1]' text
reject build '[]' doc
reject build '[$1]' missing
printf '{"a":1,"a":2}' >bad
reject get bad /a
reject get doc /c
reject text doc /a
reject merge doc text
printf "[1]" >list
reject merge doc list
reject other doc
echo 'Matched eight packets and rejected 22 malformed requests.'
