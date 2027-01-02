#!/bin/sh
# Inputs and output digests captured from the four independent comparisons.
set -eu
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
usage() { echo 'Usage: sh data_cases/check.sh [--require-history] [--observed DIR]' >&2; exit 2; }
observed=
require=no
while [ "$#" -gt 0 ]; do
    case $1 in
        --require-history) [ "$require" = no ] || usage; require=yes ;;
        --observed) [ "$#" -ge 2 ] && [ -z "$observed" ] && [ -n "$2" ] || usage; observed=$2; shift ;;
        *) usage ;;
    esac
    shift
done
root=$(CDPATH='' cd "$here/../../../../.." && pwd)
# The historical plan and validator at ba7a73b93. Read only local objects.
# The reader checks the same lengths and SHA-256 payload hashes in either
# repository format. A source archive need not have Git history at all.
local_git() { GIT_NO_LAZY_FETCH=1 GIT_ALLOW_PROTOCOL= git --no-replace-objects -C "$root" "$@"; }
history=yes
case $(local_git rev-parse --show-object-format 2>/dev/null || :) in
    sha256)
        former_plan=bee03ae1da16fed3b7df947043ecaa8adc92e6ba06ffcdf65aa7a342b6985c93
        former=c3f9d455074cbf7a288006a51ad49fadff5cf99353e0752a84fb59078e7b4acf ;;
    sha1)
        former_plan=5c5e5a8371e2c6414e0255cc6e781f4f0d7454ce
        former=1958bc759a25ec587dea79fcac1e53da6d09c948 ;;
    *) history=no ;;
esac
if [ "$history" = yes ]; then
    for part in "$former_plan" "$former"; do
        local_git cat-file -e "$part" 2>/dev/null || history=no
    done
fi
if [ "$require" = yes ] && [ "$history" = no ]; then
    echo 'The 20 historical validator checks need both original Git objects from ba7a73b93.' >&2
    exit 1
fi
former_inputs() { local_git cat-file blob "$former_plan" && local_git cat-file blob "$former"; }
if [ -z "${S1_DATA_DRIVER:-}" ]; then
    sh "$here/build.sh" "$tmp"
    S1_DATA_DRIVER=$tmp/target/debug/s1_data_cases
fi
export S1_DATA_DRIVER
driver=$S1_DATA_DRIVER
plan=$here/plans.json
validator=$root/toolchain/validate/val_body.mkt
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

lean=0
makoto=0
checked=0
missing=0
awk 'seen[$1,$2,$3]++ { exit 1 }' "$here/sources.txt"
while read -r family label first last altered candidate; do
    if [ "$first" = makoto ]; then
        # The text of the edit occurs in one module of the validator, once.
        # The digest has the lines that it takes out and puts in.
        source=$root/toolchain/validate/$last.mkt
        "$driver" validator "$family" "$plan" "$label" "$source" > "$tmp/whole"
        diff "$source" "$tmp/whole" > "$tmp/lines" && exit 1
        grep '^[<>]' "$tmp/lines" > "$tmp/changed"
        makoto=$((makoto+1))
    elif [ "$first" = former ]; then
        if [ "$history" = no ]; then missing=$((missing+1)); continue; fi
        # A POSIX pipeline reports only its final command's status. Require
        # a successful read of both objects as well as the reader's digest.
        { former_inputs && : > "$tmp/read"; } | "$driver" former "$family" "$label" > "$tmp/hash"
        test -f "$tmp/read"
        rm "$tmp/read"
        printf '%s' "$altered" | cmp - "$tmp/hash" || { echo "Changed historical digest: $family $label" >&2; exit 1; }
        checked=$((checked+1))
        continue
    else
        "$driver" proof "$family" "$plan" "$label" "$here/../$first.lean" > "$tmp/changed"
        end=$here/../$last.lean
        if [ "$first" = "$last" ]; then end=$tmp/changed; fi
        "$driver" candidate "$family" "$plan" "$label" "$end" > "$tmp/candidate-source"
        [ "$(digest "$tmp/candidate-source")" = "$candidate" ] || { echo "Changed theorem: $family $label" >&2;exit 1; }
        lean=$((lean+1))
    fi
    [ "$(digest "$tmp/changed")" = "$altered" ] || { echo "Changed source: $family $label" >&2;exit 1; }
done < "$here/sources.txt"
[ "$lean" = 50 ] && [ "$makoto" = 20 ] || exit 1
cat "$validator" "$validator" > "$tmp/twice"
reject validator loans "$plan" HalfLoan "$tmp/twice"
reject proof loans "$plan" KeptLoan "$validator"
reject candidate loans "$plan" KeptLoan "$validator"
echo 'Matched 50 changed Lean sources and target intervals, and 20 changes of the Makoto validator.'
reject_former() {
    reject former values CopiedArgument
    test ! -s "$tmp/output"
}
reject_former < /dev/null
if [ "$history" = yes ]; then
    [ "$checked" = 20 ] && [ "$missing" = 0 ] || exit 1
    local_git cat-file blob "$former_plan" | reject_former
    { dd if=/dev/zero bs=22754 count=1 2>/dev/null; local_git cat-file blob "$former"; } | reject_former
    { local_git cat-file blob "$former_plan"; dd if=/dev/zero bs=212430 count=1 2>/dev/null; } | reject_former
    { former_inputs; echo; } | reject_former
    echo 'Matched all 20 historical validator digests and rejected incomplete, substituted and trailing input.'
else
    [ "$checked" = 0 ] && [ "$missing" = 20 ] || exit 1
    echo 'Historical validator inputs unavailable. None of the 20 historical digests were checked.'
fi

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
