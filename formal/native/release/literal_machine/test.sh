#!/bin/sh
# Exercise the native interfaces separately from the archived Lean replay.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
native=$(CDPATH='' cd "$here/../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/literal-test.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd "$work" && pwd -P)
. "$native/release/literal_tools.sh"
if [ "$#" -eq 0 ]; then
    machine=$(literal_build release/literal_machine)
elif [ "$#" -eq 1 ]; then
    machine=$(CDPATH='' cd "$(dirname "$1")" && pwd -P)/$(basename "$1")
else
    echo 'usage: test.sh [literal_machine]' >&2
    exit 2
fi
cd "$work"
reject() {
    status=0
    "$machine" "$@" > partial 2> diagnostic || status=$?
    test "$status" -eq 1
    test ! -s partial
    test -s diagnostic
}

cat > selection <<'END'
{"digest":"0ce90e3cb345ab530e4b91d85c9b485874c54bf0bb0949b393a5caf3c79f2625",
 "ids":{"literal::parse":1,"literal::format":0},
 "entries":{"literal::parse":{"base":16},"literal::format":{"base":32},
 "literal::prefix_crc":{"base":64},"simdutf8::valid_utf8":{"base":80}}}
END
echo '[{"module":"literal","name":"format"}]' > names
[ "$("$machine" symbol names)" = _mk_reuse_fn0 ]
[ "$("$machine" symbols selection)" = '["_mk_fn1","_mk_fn0","_mk_reuse_fn0"]' ]
for edit in '.+.' '.[0].module="other"' '.[0].extra=1'; do
    jq "$edit" names > changed
    reject symbol changed
done
jq '.digest="changed"' selection > changed
reject symbols changed

# A return and a private body containing one indirect store and return.
echo '[[16,"c0035fd6"],[32,"c0035fd6"],[48,"01000039c0035fd6"]]' > bodies
echo '{"imports":[[92,"_exit"],[100,"_memcpy"],[104,"_memmove"]],"probes":[12]}' > linkage
echo '{"functions":[[48],[16],[32]]}' > index
literal_run slot-info | jq -e '.=={base:48,entries:[80,64],foreign:[100,104],indirect:[48]}' >/dev/null
literal_run environment index | jq -e '.=={start:16,imports:[92,100,104],probes:[12],starts:[16,32,48],stops:[92]}' >/dev/null
literal_run format-info | jq -e '.=={start:48,symbol:"_mk_reuse_fn0",pub:32,utf:80,crc:64,memcpy:100}' >/dev/null
for edit in '.[0][0]=20' '.[1][0]=48' '.[2][1]="ff"' '.[0][1]="0000xzff"' 'del(.[2])'; do
    jq "$edit" bodies > changed
    reject format-info selection changed linkage
done
for edit in '.imports=[]' '.imports+=[[108,"_memcpy"]]'; do
    jq "$edit" linkage > changed
    reject format-info selection bodies changed
done
# Although address extraction succeeded, these bare returns cannot
# establish the result ABI, cache updates or actual copy operations.
for mode in parse format cache; do reject "$mode" selection bodies linkage; done
reject cases selection bodies linkage 4
reject stores selection bodies linkage 0
for bits in 0 1 2 3; do
    jq -cn --argjson n "$bits" '[
       ("FormatCases"+($n|tostring)),
       [range(9) | [., "fixed",[],3,true]], [], "args","binders","source"
    ]' > "case$bits"
    echo '{"lines":[],"rows":[]}' > "stores$bits"
done
echo '{"base":48}' > base
"$machine" slot-final base case0 case1 case2 case3 stores0 stores1 stores2 stores3 > assembled
jq -e '.base==48 and (.groups|length)==4 and .groups[2].routes[4]==[4,"fixed",3]' assembled >/dev/null
jq '.[1][4][0]=1' case2 > changed
reject slot-final base case0 case1 changed case3 stores0 stores1 stores2 stores3
echo '{"z":0,"a":[1,2]}' > report
[ "$("$machine" report report)" = '{"a": [1, 2], "z": 0}' ]
echo 'Checked literal ABI binding, indirect stores, packet assembly and malformed paths.'
