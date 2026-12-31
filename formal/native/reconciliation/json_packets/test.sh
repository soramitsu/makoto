#!/bin/sh
# Compare with documents in the form of Python's json.dumps(sort_keys=True,
# separators=(",",":")) followed by LF.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
finished=
trap 'status=$?; rm -rf "$tmp"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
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

printf '["a","b"]' >names
printf '{"b":{"x":[1]},"a":{"x":2},"c":"\\u00e9"}' >table
printf '1\n{"q" : 2}\n' >values
printf '[["b",{}],["a",[1]]]' >pairs
expect '[["a",1,{"x":2},2],["b",{"q":2},{"x":[1]},[1]]]' rows names - +values table 'table#/x'
expect '[2,[1]]' column names 'table#/x'
printf '{"a":[1,2],"b":[]}' >arrays
printf '{"q":[7,8]}\n{"q":[9]}\n' >values2
expect '[["a",2,2,[7,8]],["b",0,1,[9]]]' rows names - @arrays '@+values2#/q' '+values2#/q'
expect '{"a":[1],"b":{}}' object pairs
expect '[["a",null,[1,2],2],["b",null,[],null]]' rows names - '?table#/y' '?arrays#' '?arrays#/1'
mkdir list_
expect 2 texts names list_
printf b | cmp - list_/00001
expect '["a","b","c"]' keys table
expect '["x"]' keys table /b
expect "$(printf '"a"\n"b"')" lines names
"$bin" lines table /b/x >got
printf '1\n' | cmp - got
printf '{"b":"x\\n","a":"\\u00e9"}' >strings
mkdir folder
expect '["a","b"]' texts strings folder
printf '\303\251' | cmp - folder/00000
printf 'x\n' | cmp - folder/00001
reject texts strings folder
reject texts table folder
reject rows names
reject rows names +names
reject rows names +strings
printf '1\n2\n3\n' >extra
reject rows names +extra
reject rows table -
reject rows names 'table#/y'
printf '["d"]' >other
reject rows other table
reject lines table
reject keys names
reject column names
reject column names '@table#/x'
reject object names
printf '[["a",1],["a",2]]' >twice
reject object twice
echo 'Matched 20 packets and rejected 37 malformed requests.'
finished=yes
