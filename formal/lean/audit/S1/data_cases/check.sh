#!/bin/sh
# Inputs and output digests captured from the four independent comparisons.
set -eu
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
case $# in
    0) observed=;;
    2) [ "$1" = --observed ] || exit 2; observed=$2;;
    *) echo 'Usage: sh data_cases/check.sh [--observed DIR]' >&2; exit 2;;
esac
if [ -z "${S1_DATA_DRIVER:-}" ]; then
    sh "$here/build.sh" "$tmp"
    S1_DATA_DRIVER=$tmp/target/debug/s1_data_cases
fi
export S1_DATA_DRIVER
driver=$S1_DATA_DRIVER
plan=$here/plans.json
root=$(CDPATH='' cd "$here/../../../../.." && pwd)
validator=$root/toolchain/validate/val_body.mkt
# The Rust validator before its removal, and the plan which changed it. Both
# are read from the history as data.
former=c3f9d455074cbf7a288006a51ad49fadff5cf99353e0752a84fb59078e7b4acf
former_plan=bee03ae1da16fed3b7df947043ecaa8adc92e6ba06ffcdf65aa7a342b6985c93
history=yes
for part in "$former" "$former_plan"; do
    git -C "$root" cat-file -e "$part" 2>/dev/null || history=no
done
reject() {
    if "$driver" "$@" > "$tmp/output" 2> "$tmp/error"; then
        echo "Accepted changed input: $*" >&2
        exit 1
    fi
    grep -q 'invalid S1 data case' "$tmp/error"
}
digest() { shasum -a 256 "$1" | cut -d' ' -f1; }
for family in values loans slices vectors; do
    "$driver" plan "$family" "$plan" > "$tmp/packet"
    jq -e --arg family "$family" '.family==$family and (.observations|length)==4' "$tmp/packet" > /dev/null
    jq --arg family "$family" 'del(.[$family].observations.OtherAnswer)' "$plan" > "$tmp/missing"
    reject plan "$family" "$tmp/missing"
done
reject plan other "$plan"
jq 'del(.loans.proofs.ConstantType)' "$plan" > "$tmp/missing"
reject plan loans "$tmp/missing"

if [ "$history" = yes ]; then
    git -C "$root" cat-file blob "$former" > "$tmp/former"
    git -C "$root" cat-file blob "$former_plan" > "$tmp/former-plan"
fi
count=0
while read -r family label first last altered candidate; do
    if [ "$first" = makoto ]; then
        # The text of the edit occurs in one module of the validator, once.
        # The digest has the lines that it takes out and puts in.
        source=$root/toolchain/validate/$last.mkt
        "$driver" validator "$family" "$plan" "$label" "$source" > "$tmp/whole"
        diff "$source" "$tmp/whole" > "$tmp/lines" && exit 1
        grep '^[<>]' "$tmp/lines" > "$tmp/changed"
    elif [ "$first" = former ]; then
        if [ "$history" = no ]; then count=$((count+1)); continue; fi
        "$driver" validator "$family" "$tmp/former-plan" "$label" "$tmp/former" > "$tmp/changed"
    else
        "$driver" proof "$family" "$plan" "$label" "$here/../$first.lean" > "$tmp/changed"
        end=$here/../$last.lean
        if [ "$first" = "$last" ]; then end=$tmp/changed; fi
        "$driver" candidate "$family" "$plan" "$label" "$end" > "$tmp/candidate-source"
        [ "$(digest "$tmp/candidate-source")" = "$candidate" ] || { echo "Changed theorem: $family $label" >&2;exit 1; }
    fi
    [ "$(digest "$tmp/changed")" = "$altered" ] || { echo "Changed source: $family $label" >&2;exit 1; }
    count=$((count+1))
done < "$here/sources.txt"
[ "$count" = 90 ]
cat "$validator" "$validator" > "$tmp/twice"
reject validator loans "$plan" HalfLoan "$tmp/twice"
reject proof loans "$plan" KeptLoan "$validator"
reject candidate loans "$plan" KeptLoan "$validator"
echo 'Matched 50 changed Lean sources and target intervals, and 20 changes of the Makoto validator.'
if [ "$history" = yes ]; then echo 'Matched the 20 changes of the former Rust validator.'
else echo 'This clone lacks the former Rust validator. Its 20 digests were not checked.'; fi

# These small records use the original selectors but include irrelevant
# functions and instructions. The optional second pass uses Rust outputs.
printf '[{},[],[]]' > "$tmp/empty"
jq -r '[.[0],.[1],(.[2]|tojson),(.[3]|tojson),.[4],.[5]]|join("\t")' "$here/records.jsonl" > "$tmp/examples"
count=0
while IFS="$(printf '\t')" read -r family label original expected name digest; do
    printf '%s' "$original" > "$tmp/record"
    "$driver" record "$family" "$plan" "$label" "$tmp/record" > "$tmp/changed"
    [ "$(cat "$tmp/changed")" = "$expected" ]
    reject record "$family" "$plan" "$label" "$tmp/empty"
    if [ -n "$observed" ]; then
        file=$observed/$family/$name
        {
            printf '['; cat "$file.json"; printf ','; cat "$file.seen"
            if [ "$family" != values ]; then printf ','; cat "$file.duty"; fi
            printf ']'
        } > "$tmp/record"
        "$driver" record "$family" "$plan" "$label" "$tmp/record" > "$tmp/changed"
        [ "$(digest "$tmp/changed")" = "$digest" ] || { echo "Changed observation: $family $label" >&2;exit 1; }
    fi
    count=$((count+1))
done < "$tmp/examples"
[ "$count" = 16 ]
echo 'Checked 16 observation edits and refusal on missing data.'
if [ -n "$observed" ]; then echo 'Matched all directed Rust and Ukehi record edits.'; fi

while read -r label module expected; do
    "$driver" prefix "$label" "$here/../$module.lean" > "$tmp/candidate"
    [ "$(digest "$tmp/candidate")" = "$expected" ]
    read -r lower upper < "$tmp/candidate"
    printf '%s.lean:%d:12: error\n' "$label" "$lower" > "$tmp/log"
    "$driver" errors "$label" "$tmp/log" "$lower" "$upper"
    reject errors "$label" "$tmp/empty" "$lower" "$upper"
    printf '%s.lean:%d:12: error\n' "$label" "$((upper+1))" >> "$tmp/log"
    reject errors "$label" "$tmp/log" "$lower" "$upper"
done <<'CASES'
DoubleDrop DataInstance 4cf8ad717ab2f37e2bc1d89b26dd29b9270fbbdad1e6a56df5a1c20e4f2b88c5
ReversedOrder DataInstance 581c98fc00dee3794d2c0f9db3266e6330bb9cfe091b8bcdf9cb52cd78300ce1
IgnoreFault DataRelations 4e5e99b0879526a061fc358f7321c3c2fd0724b0af0ecbf3a94ddb9660d612b3
CASES
echo 'Checked three changed certificates and their Lean error locations.'
