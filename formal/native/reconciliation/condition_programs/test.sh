#!/bin/sh
# Synthetic source trees with independent reference output hashes.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/condition_programs
else
    bin=$1
fi
cd "$tmp"
reject() {
    if "$bin" "$@" > out 2> err || [ -s out ]; then
        echo "unexpected acceptance of $*" >&2
        exit 1
    fi
    grep -q 'invalid condition' err
}
matches() {
    test "$(shasum -a 256 "$1" | cut -d' ' -f1)" = "$2"
}
types=$here/locals.json
edits=$here/edits.json
jq -nc '
  [["assign","result",["var","undefined"],false],
   ["match",["slice",["var","cond"],["lit","3"],["lit","1"]],
     [["0b000","0b001","0b010","0b011","0b100","0b101","0b110","0b111"][] |
       [.,[["assign","result",["==",["var","PSTATE.Z"],["lit","0b1"]],false]]]]],
   ["if",["!=",["var","cond"],["lit","0b1111"]],
     [["assign","result",["call","not_bool",[["var","result"]]],false]],[]],
   ["eval",["call","return",[["var","result"]]]]]
' > sail
jq -c '[.[] | ["declare",.[0],.[1]]] + [
    ["assign","zcbz31254",["==",["var","zPSTATE.zN"],["call","UINT64_C",[["lit","1"]]]],false],
    ["test",["var","zcbz31254"],41],["return",["var","zcbz31254"]]]' "$types" > generated
jq -cs '[.[0],.[1],.[0],.[0],.[1],.[1],.[1],.[1]]' sail generated > trees
"$bin" sail-steps sail > steps
matches steps ce24dbfabc6418d952983a715f413af187f3d24ea732608a246a50da6da86675
"$bin" declarations generated "$types" > code
matches code 8019c55942760dcc9de2b3efc3b312a996b5ad8e09f618f64d735b16025fab7b
"$bin" render trees "$types" "$edits" > module
matches module ca4ae45508f6baadca0d835466331305451e483b3f1b7ae8570fcae47c6a4d38
for edit in '.[0][1] = "flags"' '.[1][2] |= .[1:]' '.[1][2][1][0] = "0b012"' \
    '.[2][3] = [["reject"]]' '.[3][1][1] = "continue"'
do
    jq -c "$edit" sail > bad
    reject sail-steps bad
done
i=0
while [ "$i" -lt 39 ]; do
    jq -c --argjson i "$i" '.[$i][2] |= if . == "bool" then "uint64_t" else "bool" end' generated > bad
    reject c-code bad "$types"
    grep -q "unexpected condition declaration $(jq -r ".[$i][1]" generated)" err
    i=$((i+1))
done
for edit in '.[0] = .[1]' '.[40][2] = 40' '.[40][2] = 42' '.[41][1][1] = "missing"' \
    '.[41][1] = ["lit","0xfffffffffffffffff"]' '.[39][2][0] = "other"' \
    '.[39][2] = ["call","UINT64_C",[["var","zcond"]]]'
do
    jq -c "$edit" generated > bad
    reject c-code bad "$types"
done

# Source selection and renaming are separate from the parser.
printf 'function ConditionHolds cond = {\n  sample\n}\n' > base
printf 'bool zConditionHolds(uint64_t zcond)\n{\n  case_5646: ; case_5645: ;\n}\n' > model
"$bin" inputs base model > definitions
jq -e 'length == 2 and (.[0] | endswith("sample\n}"))' definitions >/dev/null
"$bin" rename generated "$types" model > changed
grep -q 'case_5340: ; case_5341: ;' changed
cat base base > twice
reject inputs twice model
reject syntax definitions "$edits"
reject c-source base
jq -c '.[1][1] = .[0][1]' generated > bad
reject rename bad "$types" model
echo "condition_programs matched both step lists. Refused 39 type substitutions and 16 structural edits."
