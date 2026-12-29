#!/bin/sh
set -eu

here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    bin=$temp/target/debug/wire_tables
else
    bin=$1
fi
cd "$temp"
reject() {
    if "$bin" "$@" >out 2>err || [ -s out ]; then
        echo "Unexpected acceptance of $*" >&2
        exit 1
    fi
    grep -q 'invalid wiring' err
}
matches() {
    test "$(shasum -a 256 "$1" | cut -d' ' -f1)" = "$2"
}
# Expected file hashes come from the independent Python drivers.
jq -cn '[range(5) as $k|[range(256) as $n|
    if $k==4 and $n!=1 then []
    elif $n==0 then [range(33)|0]
    else [range(33)|(.+$n+$k)%33+2] end]]|[.,.]' > wires
jq -cn '["arg",0,255] as $a |
    ["bor",["inv",["xor",$a,0]],["band",1,5]] as $logic |
    ["pack",32,["signed",32,$logic],["slice",0,4,["adc",1,2,0]]] as $expr |
    ["branch",["equal",$a,5],
        ["finish",[["flag",2,$expr],["getC"],["get",$a],["put",$a,["shift",0,1,2,3]]]],
        ["finish",[["pc",["shiftC",3,4,5,6]],["exception",["nzcv",1,2,0]]]]] as $tree |
    [range(68)|{target:"target\(.)",parameters:[["imm32"],["carry"],["shift_t"],["setflags"],["reg"]],
        limits:[32,1,4,1,15],source:$tree,generated:["finish",[]]}]' > plans
jq -cn '[range(146)|[.,"decoder\(.)",0,"target\(.%68)",.%57]]' > calls
a="$here/EffectA32Rows.lean.in"
b="$here/IntegratedBank.lean.in"
"$bin" program wires "$a" plans calls > source
matches source e2d9044fe3d39da24df71dd618b57dc8bc0352a0758621788e2766a36d45ee2f
"$bin" bind wires "$b" source > proof
matches proof d49827b3400cab8bf3158de7d143587830b5bbae2e96b67d721658462489eda2
for edit in 'del(.[1])' 'del(.[0][2])' 'del(.[0][0][255])' '.[1][0][0][0]=1' \
            '.[1][0][0][0]=35' '.[1][0][0]=[]' 'del(.[1][0][0][0])'; do
    jq -c "$edit" wires > bad
    reject bind bad "$b" source
    reject program bad "$a" plans calls
done
for edit in '.[0][2]=1' '.[0][3]="missing"' '.[1][1]="bad name"' 'del(.[0])'; do
    jq -c "$edit" calls > bad
    reject program wires "$a" plans bad
done
for edit in '.[0].source[0]="other"' 'del(.[0].limits[0])' '.[1].target="target0"'; do
    jq -c "$edit" plans > bad
    reject program wires "$a" bad calls
done
jq -c '.[0][0][0][0]=2' wires > changed
reject bind changed "$b" source
sed 's/def generatedBank/def otherBank/' source > bad
reject bind wires "$b" bad
cat source source > bad
reject bind wires "$b" bad
echo 'Matched 68 paired trees, 146 transfers and both 1,280-entry banks.'
