#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    bin=$temp/target/debug/public_preflight
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$temp"
reject() {
    if "$bin" "$@" >partial 2>err || [ -s partial ]; then
        echo "Unexpected acceptance: $*" >&2
        exit 1
    fi
    grep -qx 'invalid public encoder preflight' err
}
printf '%u' "$((0x12009c00))" > operand
test "$("$bin" mask operand)" = 16711935
printf '%u' "$((0x92410000))" > operand
test "$("$bin" mask operand)" = 9223372036854775808
for word in 0x12400000 0x9240fc00 0x100000000; do
    printf '%u' "$((word))" > operand
    reject mask operand
done
printf '["_makoto_13norito_string_7strings_encode",2368,2368,0,660]' >entry
xxd -r -p "$here/encoder.hex" >code
src="$here/layout.json"
"$bin" plan "$src" code entry >plan
test "$(shasum -a256 <plan | cut -d' ' -f1)" = aec97fe14b07f889d77f6c290eb777d7d1f810ac92260ba76fc5090bcd70551d
jq -e '.[0] == [0,1,1] and (.[1]|length) == 737 and .[2].checked_words == 41 and
    .[2].max_steps_to_partition == {"success":77,"short-or-oversize":77,"bad-alignment":4}' plan >/dev/null
# Reordering the declarations must change the actual positions selected.
jq '.fns |= reverse | .types[0].Enum.variants |= reverse | .types[0].Enum.variants |= .[1:]' "$src" >permuted
"$bin" plan permuted code entry >second
jq -e '.[0] == [1,0,0]' second >/dev/null
for edit in '.types[1].Struct.fields[0].ty.Array[1]+=1' '.types[1].Struct.fields |= reverse' \
    '.types[0].Enum.variants=[]' '.types[0].Enum.variants += ["Compact"]' \
    '.fns[0].name.name="start"' '.fns[1].name.name="width"' '.fns += [.fns[0]]'; do
    jq "$edit" "$src" >changed
    reject plan changed code entry
done
for edit in '.[2]+=4' '.[3]+=4' '.[4]-=1' '.[4]+=4' '.[0]="other"'; do
    jq "$edit" entry >badentry
    reject plan "$src" code badentry
done
# Each prologue save, both observed descriptor loads and all three exits.
for pc in 0 4 5 6 7 8 9 10 21 33 41 68 69 157 158 159 160 161 162 163 164; do
    case "$pc" in
        21) word=756868f8 ;;
        33) word=330440f9 ;;
        *) word=00000000 ;;
    esac
    sed "$((pc+1))s/.*/$word/" "$here/encoder.hex" | xxd -r -p >mutant
    reject plan "$src" mutant entry
done
printf '(alignment : BitVec 64) (capacity : BitVec 64) (length : BitVec 64)' >params
printf 'alignment == length = true' >goal
audit="$here/../../core_axioms.lean.inc"
"$bin" render params goal "$audit" >Prepared.lean
grep -Fqx "theorem preflight $(cat params) :" Prepared.lean
grep -Fqx "  $(cat goal) := by" Prepared.lean
grep -Fqx '  bv_decide (config := {binaryProofs := false, trimProofs := false, timeout := 180})' Prepared.lean
grep -Fqx 'run_cmd checkCoreAxioms `preflight true' Prepared.lean
: >empty
reject render goal goal "$audit"
reject render params empty "$audit"
reject render params goal empty
reject plan "$src" code
reject plan "$src" code entry empty
echo 'Matched 41 instructions and 737 operations. Rejected 21 word edits, 12 binding changes and five malformed requests.'

# The benchmark adapter has a direct capacity argument and stores the
# failure bit on the private stack. Exercise both optimizer layouts.
for abi in checked release; do
    if [ "$abi" = checked ]; then
        pc=5356
        size=376
        count=53
        total=89
        alignment=35
        indices="0 3 5 7 15 18 22 25 27 28 29 31 32 33 36 53 57 92 93"
        sha=99f179996367b6deee5b63a794bd0c8d6fd46104297639a1794785b69c5d07f6
    else
        pc=6360
        size=448
        count=52
        total=88
        alignment=34
        indices="0 3 4 6 14 17 21 24 26 27 28 30 31 32 35 52 53 110 111"
        sha=ee590a17ebadf6cc5e32729c4b2a0804561175450e3c0dcae2ef357ebbf83b92
    fi
    printf '["_makoto_encode_prepared",%d,0,%d]' "$pc" "$size" >metadata
    xxd -r -p "$here/$abi.hex" >body
    "$bin" "$abi" "$src" body metadata >"$abi"
    test "$(shasum -a 256 <"$abi"|cut -d' ' -f1)" = "$sha"
    jq -e --argjson count "$count" --argjson total "$total" --argjson align "$alignment" '
        (.[1]|length)==615 and .[2].checked_words==$count and .[2].max_steps_to_partition ==
        {"success":$total,"short-or-oversize":$total,"bad-alignment":$align}' "$abi" >/dev/null
    for i in $indices; do
        sed "$((i+1))s/.*/00000000/" "$here/$abi.hex" | xxd -r -p >changed
        reject "$abi" "$src" changed metadata
    done
    reject "$abi" "$src" code entry
    reject plan "$src" body metadata
done
"$bin" goal params goal >theorem
sed -n '/^theorem preflight /,/^  bv_decide /p' Prepared.lean >expected
cmp expected theorem
reject goal params empty
reject goal params goal empty
echo 'Matched both timed guard layouts and theorem text. Rejected 38 edited words, four ABI mismatches and two bad theorem requests.'
