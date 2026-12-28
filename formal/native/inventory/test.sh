#!/bin/sh
# Check the proof dependency fixed point and the machine call frontier
# independently. The synthetic addresses are 0x100, 0x104, 0x108 and 0x10c.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/inventory.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    checker="$tmp/target/debug/inventory"
else
    checker=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
record() {
    printf '%b\001\000\000\000\000\000\000' "$1"
    printf '\004\000\000\000\000\000\000\000'
    printf '%b\000\000\000\000\000\000\000%b' "$2" "$3"
}
# a calls a helper which tail-calls b. c directly calls b.
{
    record '\0000' '\0001' '\0001\0000\0000\0224'
    record '\0004' '\0000' '\0001\0000\0000\0024'
    record '\0010' '\0001' '\0300\0003\0137\0326'
    record '\0014' '\0001' '\0377\0377\0377\0227'
} > code
[ "$(wc -c < code)" -eq 112 ]
digest=$(printf '\001\000\000\224' | shasum -a 256 | cut -d ' ' -f 1)
cat > good <<JSON
{"entries":[[7,"m::a"],null,[5,"m::b"],[1,"m::c"]],
 "groups":[[{"name":"m::a","id":7,"address":256,"bytes":4,"machine_sha256":"$digest",
             "requires_entries":["m::b"],"assumes":["certified m::b","Darwin memcpy"]},
            {"name":"m::b","assumes":["m::a"]},
            {"name":"m::c","assumes":["certified m::a"]}],
           [{"name":"m::b","anchor":true}]]}
JSON
echo '[[[0,2],[2,0],[3,0],[2]],[[2],[],[],[2]]]' > expected
"$checker" good code > result
diff -u expected result
echo '{"entries":[[7,"m::a"],null,[5,"m::b"],[1,"m::c"]],"groups":[]}' > partial
"$checker" partial code | grep -Fx '[[],[[2],[],[],[2]]]' >/dev/null
refuse() {
    if "$checker" "$1" "$2" > out 2> err || [ -s out ]; then
        echo "inventory accepted $3 or published a partial result" >&2
        exit 1
    fi
}
for edit in 's/7,"m::a"/7,"m::b"/' 's/7,"m::a"/5,"m::a"/' 's/null/[4,"m::d"]/' \
    's/"id":7/"id":0/' 's/"address":256/"address":257/' 's/"bytes":4/"bytes":3/' \
    's/"name":"m::c"/"name":"m::b"/' 's/"name":"m::c"/"name":"m::z"/' \
    's/"anchor":true/"checker":"extra"/' 's/"anchor":true/"requires_entries":["m::a"]/' \
    's/"anchor":true/"requires_entries":["m::z"]/' 's/"anchor":true/"requires_entries":4/' \
    's/"anchor":true/"requires_entries":[4]/' 's/certified m::a/certified m::z/' \
    "s/$digest/bad/"; do
    sed "$edit" good > bad
    if cmp -s bad good; then echo "ineffective mutation $edit" >&2; exit 1; fi
    refuse bad code "$edit"
done
head -c 111 code > truncated
refuse good truncated truncation
# The helper branches back to a, forming a linked cycle.
{ head -c 52 code; printf '\377\377\377\027'; tail -c 56 code; } > cycle
refuse good cycle cycle

# The ranges point straight at the code in the same fixture, bypassing
# the headers. Core slots are ordered independently of function starts.
cat > linked.json <<JSON
{"functions":[[256,24,4],[260,52,4],[264,80,4],[268,108,4]],
 "fns":[{"module":"m","name":"c"},null,{"module":"m","name":"b"},{"module":"m","name":"a"}],
 "bound":[[0,268],[2,264],[3,256]],
 "labels":["first","empty","second"],
 "groups":[[{"name":"m::a","id":3,"address":256,"bytes":4,"machine_sha256":"$digest",
             "requires_entries":["m::c","m::b"],"assumes":["certified m::b","Darwin memcpy"]},
            {"name":"m::b","assumes":["m::a"]},
            {"name":"m::c","extra":{"number":18446744073709551617}}],
           [],[{"name":"m::b","anchor":true}]]}
JSON
cat > full <<JSON
[{"m::a":[{"address":256,"assumes":["certified m::b","Darwin memcpy"],"bytes":4,"id":3,"machine_sha256":"$digest","name":"m::a","checker":"first","requires_entries":["m::b","m::c"]}],"m::b":[{"assumes":["m::a"],"name":"m::b","checker":"first","requires_entries":["m::a"]},{"anchor":true,"name":"m::b","checker":"second","requires_entries":[]}],"m::c":[{"extra":{"number":18446744073709551617},"name":"m::c","checker":"first","requires_entries":[]}]},{"m::a":["m::b"],"m::b":[],"m::c":["m::b"]}]
JSON
"$checker" linked linked.json code > result
diff -u full result
for edit in 's/0,268/0,269/' 's/0,268/2,268/' 's/2,264/2,256/' \
    's/,\[3,256\]//' 's/108,4/109,4/' 's/52,4/25,4/' 's/260,52,4/260/' \
    's/"empty","second"/"empty"/' 's/"second"/"first"/' \
    's/"anchor":true/"requires_entries":["m::a"]/' 's/"id":3/"id":4/' \
    's/"anchor":true/"checker":false/' 's/"anchor":true/"anchor":true,"anchor":1/'; do
    sed "$edit" linked.json > bad
    if cmp -s bad linked.json; then echo "ineffective mutation $edit" >&2; exit 1; fi
    if "$checker" linked bad code > out 2> err || [ -s out ]; then
        echo "linked inventory accepted $edit or published a partial result" >&2
        exit 1
    fi
done
echo 'inventory identity, dependency and machine graph checks passed'
