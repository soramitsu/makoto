#!/bin/sh
# Full-cardinality fixture inputs are independent of the Makoto reader.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/a32_bindings
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
plan=$here/bindings.json
jq -c -f "$here/fixture.jq" "$plan" > fixture
jq -r '.text' fixture > text
for name in select bind boundary controls; do
    jq -c ".$name" fixture > "$name"
    "$bin" "$name" "$plan" "$name" text > "$name.out"
done
matches() {
    test "$(shasum -a 256 "$1.out" | cut -d' ' -f1)" = "$2"
}
matches select 84245f853068a466aeddf8b433ff52b7e778cd8e5615ed4e2d836cfd26ce7f8a
matches bind 2e6d00c0c0700e03831583a0dba17ec50c9c7b5ffc74f7afd08f2f97cf213430
matches boundary 1bf99272a40a9af14f18c5d941e443cabff45f0c9d36080849f0b067d9e6f472
matches controls b1c94e9117aa04cbc0b1d67ff28510511a0a3e11dfa0e489b89b332561f8e70b
jq -c '[.,[.[0][]|{target:.[0],sailBody:.[1],cBody:.[2],
   conversions:[1,2],source_steps:7,c_steps:9}],[{},{}]]' select.out > report
"$bin" report "$plan" report > counts
jq -e '.=={methods:{adc:29,logical:33,multiply:6},source_steps:476,
   c_steps:612,machine_conversions:136,helpers:[{},{}]}' counts >/dev/null
echo 'Matched 68 flag writers, 146 gated transfers, 57 programs and 675 argument positions.'
reject() {
    if "$bin" "$@" >out 2>err || [ -s out ]; then
        echo "unexpected acceptance of $*" >&2
        exit 1
    fi
    grep -q 'invalid A32 effect' err
}
change() {
    jq -c "$2" "$1" > altered
    reject "$1" "$plan" altered text
}
for edit in '.[0].t100.file="x"' '.[1].t100[1]="()"' '.[1].t100[3]=""' \
            '.[1].t101[2]=""' '.[2][0]="t100"' '.[2]|=.[1:]'; do
    change select "$edit"
done
for edit in '.[1][2][4]=false' '.[1][3][5]=0' '.[1][0][3]=2' '.[1][1][2]=3' \
            '.[2][11][1]=1' '.[2]|=.[1:]' '.[3][8][0]=false' '.[3][9][1]=99' \
            '.[4].rows[1]|=.[1:]' '.[4].calls.d0[0]=9999' '.[5].d0.target="t102"' \
            '.[5].d1.calls[0][1]|=.[1:]' '.[5].d2.calls+=.[5].d2.calls'; do
    change bind "$edit"
done
for edit in '.ALUExceptionReturn=""' '.BXWritePC|=sub("x =";"y =")' \
            '.undefined_Constraint|=sub("return zcbz312";"return zcbz313")' \
            '.__UNKNOWN_Constraint|=sub("return";"} return")' \
            '.ConstrainUnpredictable+=" zwhich"'; do
    change boundary "$edit"
done
for edit in 's/SRType_RRX/SRType_LSL/' 's/Constraint_NOP/Constraint_NONE/' \
            's/Unpredictable_A32FORCEALIGNPC/x/'; do
    sed "$edit" text > changed
    reject boundary "$plan" boundary changed
done
cat text text > duplicate
reject boundary "$plan" boundary duplicate
for edit in '.[0]|=.[1:]' '.[0][0][1]=""' '.[1][1].ASR_C="shiftr("'; do
    change controls "$edit"
done
change report '.[1][0].sailBody="changed"'
change report '.[1]|=reverse'
sed 's/956266/956267/' "$plan" > wrong
reject select wrong select
echo 'Matched both sets of boundary hashes and all 356 source and generated-body edits.'
