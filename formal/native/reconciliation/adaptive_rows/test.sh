#!/bin/sh
# Replay both stages, from Core through the exact DIMACS bytes.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
build() {
    pkg=$dir/$1
    mkdir "$pkg"
    cp -R "$here/../$1/src" "$here/../$1/Kamotsu.toml" "$pkg/"
    "${KAMOTSU:-kamotsu}" --package "$pkg" build >&2
    echo "$pkg/target/debug/$1"
}
absolute() {
    echo "$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")"
}
if [ "$#" -gt 0 ]; then reader=$(absolute "$1"); else reader=$(build adaptive_rows); fi
if [ "$#" -gt 1 ]; then circuit=$(absolute "$2"); else circuit=$(build path_formulas); fi
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}

cd "$dir"
gzip -dc "$here/rows.json.gz" >fixture
jq -cj .model fixture >model
printf 'p cnf 1 2\n1 0\n-1 0\n' >before
printf 'p cnf 1 2\n1 0\n1 0\n' >after
check() {
    jq -cj --arg name "$1" '.[$name]' fixture >program
    "$reader" controls "$1" program model >data
    jq -ce --argjson counts "$2" --argjson n "$3" '
        (.statements | [.add_room,.valid_payment,.valid_maintenance,.record_mixed,.record_room])==$counts
        and (.controls|length)==$n and ([.controls[][0]]|unique|length)==$n' data >/dev/null
    jq -cj .expression data >expression
    "$circuit" expression expression >actual
    test "$(digest actual)" = "$4"
    # The same concrete row must refute just the changed candidate.
    i=0
    while [ "$i" -lt "$3" ]; do
        jq -cj ".controls[$i][1]" data >expression
        "$circuit" expression expression >actual
        cmp before actual
        jq -cj ".controls[$i][2]" data >expression
        "$circuit" expression expression >actual
        cmp after actual
        i=$((i+1))
    done
}
check adaptive '[11,38,21,51,95]' 5 bdd03f0a97571abb1a6d5bd515d8beba3b7b2dafd6bfb8c32c1d58dd4f6c9fce
check valid-first '[11,38,21,51,62]' 5 5c6956c92559c3b0c07b7df330d0a356d250c0357b66a552f0d896714ea97af8
check payment-first '[11,38,21,51,65]' 5 6cf3df47c70bfdfea59c51e34f73e9fb66c32a176c63b285c17be8d35ceca105
for name in residual leading collected; do
    check "$name" '[11,38,21,48,65]' 6 90797d4d184e5c5218bcaad25715076640c06e02feb7a95c4e0b05bdab896ada
done

# Replay the archived numbering using the same compiled operations.
jq -cj '.adaptive | .[18].body[-1].site=41 | .[19].body[-1].site=23 | .[21].body[-1].site=98' fixture >prior
"$reader" controls adaptive prior model >data
"$reader" project adaptive prior model >plain
jq -cj 'del(.controls)' data >expected
cmp plain expected
jq -cj .expression plain >expression
"$circuit" expression expression >actual
test "$(digest actual)" = bdd03f0a97571abb1a6d5bd515d8beba3b7b2dafd6bfb8c32c1d58dd4f6c9fce

reject() {
    if "$reader" "$@" >out 2>error || [ -s out ]; then
        echo "accepted altered Core input ($*)" >&2
        exit 1
    fi
    grep -Fxq 'invalid adaptive Core row' error
}
for edit in '.[16].name.name="other"' '.[20].params[0].mode="Value"' \
            '.[16].body[0].kind.Ghost={}' '.[16].body[-1].kind.Return.value={"Moved":1}' \
            '.[16].body[-1].kind.Return.value={"Const":{"Int":{"ty":"U8","value":"256"}}}' \
            '.[16].body[-2].kind.Let.rv.Struct.ty=2' '.[16].body[0].kind={"Assign":{}}' \
            'del(.[16].body[-1])' '.[16].body[0].site=.[16].body[-1].site' \
            '.[21].body[0].kind.If.then_block[0].kind.Call.args[0].Mut.local=1' \
            '.[16].body += [(.[16].body[0]|.site=222)]' \
            '.[21].body[0].kind.If.then_block[0].kind.Call.callee.Fn=21' \
            '.[16].body[0].kind.Let.rv.Load.local=1'; do
    jq -cj "$edit" prior >bad
    reject project adaptive bad model
done
reject project unknown prior model
reject project adaptive prior model extra
jq -cj '.[1][0]=1' model >bad
reject project adaptive prior bad
echo 'Matched six fast-row formulas, distinguished 33 edits and rejected 16 malformed inputs.'
