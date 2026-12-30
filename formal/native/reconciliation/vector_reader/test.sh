#!/bin/sh
# Digests from the original independent Sail and C readers.
# The pinned ARM input packet is exercised separately by effect_vector.sh.
set -eu
KAMOTSU=${KAMOTSU:-kamotsu}
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "$KAMOTSU" --package "$tmp" build >&2
    bin=$tmp/target/debug/vector_reader
else
    bin=$1
fi
cd "$tmp"
reject() {
    if "$bin" "$@" > out 2>err || [ -s out ]; then
        echo "Unexpected acceptance of $*" >&2
        exit 1
    fi
    test -s err
}
matches() {
    test "$(shasum -a 256 "$1" | cut -d' ' -f1)" = "$2"
}
samples=$here/samples.json
"$bin" catalog > catalog
matches catalog d2b8ceda11166ef7402f632289a96e68cf9ac79f08303faa7f2e84db23a8e1d2
for i in 0 1 2 3 4 5 6 7 8 9 10 11 12; do
    jq -c ".[$i]" "$samples" > flat
    "$bin" generated flat >> rows
    printf '\n' >> rows
    jq -cs --argjson i "$i" '.[1][0] as $p |
        [.[0][1][$i][2],"("+($p|map(.[0])|join(", "))+")",$p]' catalog flat > sail
    test "$("$bin" source sail)" = "$(jq -r ".[1][$i][0]" catalog)"
    jq -c '.[0] |= sub("P_set";"X_set")' sail > bad
    reject source bad
    jq -c '.[2] |= reverse' sail > bad
    reject source bad
    jq -c '.[3][1][1]=["var","true"]' flat > bad
    reject generated bad
    jq -c '.[2] |= reverse' flat > bad
    reject generated bad
done
matches rows 47e70cf9bbf9e1ca0087d4300c9dd27f1e65d0480fa040a9f7a7ab47b31bbd55

# Perturb the induction variable, the unique back edge, a loop-carried
# temporary, one flag and the C tag order.
for edit in '.[3][15][2]=["lit","1"]' '.[3][38]=["jump",21]' \
            '.[3][29]=["assign","zmask",["var","zmask"],false]' \
            '.[3][40][1]="zPSTATE.zC"' '.[3][37][2][2]=["lit","2"]'; do
    jq -c ".[2] | $edit" "$samples" > bad
    reject generated bad
done
jq -c '.[10]| walk(if .=="zCmp_EQ" then "zCmp_NE" else . end)' "$samples" > bad
reject generated bad
echo 'Predicate templates, paths, C induction, flag writes and refusals passed.'

# Includes the ordinary and constant-zero move paths, so each closed
# template is exercised and one template has two independent C inputs.
forms=$here/Remaining.json
transfers=$here/transfers.json
matches "$forms" 73f96de6ef3dfeae26008b60ca27f4dac67305e91a18f277e79778d28e5f0ffd
for i in 0 1 2 3 4 5 6 7 8 9 10 11 12; do
    jq -c ".[$i]" "$transfers" > flat
    "$bin" generated-sve flat >> results
    printf '\n' >> results
    jq -c '.[3][1][1]=["var","true"]' flat > bad
    reject generated-sve bad
    j=$i
    if [ "$i" = 12 ]; then j=5; fi
    jq -c ".[$j][1:]" "$forms" > sail
    test "$("$bin" source-sve sail "$forms")" = "$(jq -r ".[$j][0]" "$forms")"
    jq -c '.[1] |= sub("by 1 in";"by 2 in")' sail > bad
    reject source-sve bad "$forms"
done
matches results ee6731783e02f03d9c185e1851ed9d8bf368cabefe8a2c813920e662d64c4f11
for edit in '.[5] | .[4]=false' '.[5] | .[5]=[0]' '.[12] | .[5]=[0,1]' \
            '.[0] | .[3][26][1][1]="lt"' \
            '.[8] | walk(if .=="sail_assert" then "sail_assert_ignored" else . end)'; do
    jq -c "$edit" "$transfers" > bad
    reject generated-sve bad
done
printf 'real zgaz314; update_lbits(zs,zstate);' > text
test "$("$bin" prepare-sve text)" = '1sail_int zgaz314; zElem_set(ze,zstate);'
for text in 'zs + ze' 'update_lbits(a); zElem_set(b);'; do
    printf %s "$text" > bad
    reject prepare-sve bad
done
printf 'wireXor(zelement1, zelement2)' > bad
reject prepare bad
echo 'Deferred vector templates, arithmetic, guard, bit-store and index controls passed.'

# Synthetic Sail and independently flattened C cases selected from the
# single-loop family. The C transcript includes costs and narrowing sites.
loops=$here/loops.json
for i in 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18; do
    jq -c "[.rows[$i][0],.pattern,.params]" "$loops" > sail
    jq -c "[.params,\"unit\",.args,.rows[$i][1]]" "$loops" > flat
    "$bin" vector-s sail > left
    "$bin" vector-c flat > right
    test "$(cat left)" = "$(jq -c '.[0]' right)"
    cat left >> sail-rows
    printf '\n' >> sail-rows
    cat right >> c-rows
    printf '\n' >> c-rows
    jq -c '.[0] |= sub("by 1 in inc";"by 2 in inc")' sail > bad
    reject vector-s bad
    jq -c '.[3][1][1]=["var","true"]' flat > bad
    reject vector-c bad
done
matches sail-rows 2ecef4bb285f060398eee2cc707b74c49cbcdc2ff617533b0bef062fdb46bfcd
matches c-rows e264bf63d1e3ff3e5a13f6ae7bbe5fe45f78e67354eeda4c6046a35809c772b8
jq -c '[.rows[0][0],.pattern,.params]' "$loops" > sail
jq -c '[.params,"unit",.args,.rows[0][1]]' "$loops" > flat
for edit in '.[2] |= reverse' '.[0] |= sub("Z_set";"X_set")' \
            '.[0] |= sub("VL = VL";"VL = imm")' '.[0] |= sub("Elem_set";"Other")' \
            '.[0] |= sub("esize, e\\)";"esize, e < d < v)")' \
            '.[0] |= sub("esize, e\\)";"esize, operand[1])")' \
            '.[0] |= sub("result = Elem_set";"if v then { result = Elem_set")' \
            '.[0] |= sub("result = Elem_set";"if v then { () }; if d then { () }; if n then { () }; if VL then { () }; if g then { () }; if imm then { () }; if sel then { () }; if esize then { () }; result = Elem_set")'; do
    jq -c "$edit" sail > bad
    reject vector-s bad
done
for edit in '.[2] |= reverse' '.[3][9][2][1]="1"' '.[3][11][2][1]="2"' \
            '.[3][14][1][0]="<"' '.[3][17][1][1]="other"' \
            '.[3][20][1][1]="zX_set"' '.[3][19][1]=13'; do
    jq -c "$edit" flat > bad
    reject vector-c bad
done
echo 'Single-loop expressions, decision trees, induction and narrowing controls passed.'

# Count transfers retain generated parameter names. All ten source
# spellings have a corresponding independently flattened C definition.
counts=$here/counts.json
i=0
for name in count add sub qadd qsub zadd zsub zqadd zqsub pred; do
    jq -j ".[$i][0]" "$counts" > sail
    jq -c ".[$i][1]" "$counts" > flat
    test "$("$bin" count-s sail)" = "$name"
    "$bin" count-c flat > row
    test "$(jq -r '.[0]' row)" = "$name"
    cat row >> count-rows
    printf '\n' >> count-rows
    sed 's/DecodePredCount(pat, esize)/DecodePredCount(esize, pat)/' sail > bad
    reject count-s bad
    jq -c '.[3][1][1]=["var","true"]' flat > bad
    reject count-c bad
    jq -c '.[2] |= reverse' flat > bad
    reject count-c bad
    if [ "$name" = pred ]; then
        for op in zPSTATE.zC lt zsetflags; do
            jq -c --arg op "$op" 'walk(if .==$op then "altered" else . end)' flat > bad
            reject count-c bad
        done
    else
        jq -c 'walk(if .=="mult_int" then "add_int" else . end)' flat > bad
        reject count-c bad
    fi
    case "$name" in
        z*|pred)
            jq -c 'walk(if .==">" then "<" else . end)' flat > bad
            reject count-c bad ;;
    esac
    i=$((i+1))
done
matches count-rows d1548f00199e419ff6b11e7299b7d27e419140ee9dc681fecac11f0470592f65
echo 'Count transfers, visits, scaling, flags and induction controls passed.'
