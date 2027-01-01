#!/bin/sh
# usage: test.sh [SAIL_TRIALS]
# Compare the operands, the terms, the programs and the predicted effects
# with those of the Capstone and Z3 observer that this program replaced.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
finished=
trap 'status=$?; rm -rf "$dir"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    bin=$dir/sail_trials
    sh "$here/../../toolchain.sh" --ordinary "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$here" "$bin" >&2
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}
cd "$dir"

xxd -r -p "$here/fixtures/words" >words
gzip -dc "$here/fixtures/rows.gz" >rows
"$bin" rows words >found
cmp rows found
# The quotient of a division is an input of its own.
printf '\052\011\312\232' >word
"$bin" rows word >found
cat >expected <<'EOF'
[["x9","x10"],["pc","x10"],[],0,[[["input",64],["input",64],["literal",64,"0010000000001000000000000000000010000000000000000000000000000000"],["literal",64,"0000000000000000000000000000000000000000000000000000000000000000"],["=",0,1,3],["input",64],["ite",64,4,3,5]],[0,1,2,6]]]
EOF
cmp expected found

shared=$here/../vector_operands
for kind in chain slices; do
    gzip -dc "$shared/fixtures/$kind.observations.gz" | jq -c '.observations |= .[0:1949]' >expected
    # The packet holds the batch address, its code, the scalar address and its code.
    gzip -dc "$shared/fixtures/$kind.gz" >code
    batch=$(head -c 1696 code | tail -c 1688 | xxd -p | tr -d '\n')
    scalar=$(tail -c 6108 code | xxd -p | tr -d '\n')
    jq -c --arg batch "$batch" --arg scalar "$scalar" \
        '{words:.words,regions:[[.observations[0][0],$batch],[.observations[422][0],$scalar]]}' expected >plan
    "$bin" operands plan >found
    cmp expected found
done

# predict FAMILY PROGRAM EFFECTS STATES TABLE...
predict() {
    family=$1 program=$2 effects=$3
    gzip -dc "$here/fixtures/$4.states.gz" >states
    shift 4
    "$bin" program "$family" "$@" >found
    test "$(digest found)" = "$program"
    "$bin" effects "$family" states "$@" >found
    test "$(digest found)" = "$effects"
}
reject() {
    reason=$1
    shift
    code=0
    "$bin" "$@" >found 2>errors || code=$?
    test "$code" = 1
    test "$(cat errors)" = "$reason"
}
gzip -dc "$shared/fixtures/chain.gz" >code
predict 0 ae3181f4bed9bfa7dabdc0d56c0d23d8f8dc0fa5356ec8b2d7217fa65d634538 \
    3bf25d4ae967a3b607cf97e95a91520f6982738934d2e186474765aa0807f9e3 grouped grouped code
head -c 1597640 states >short
reject 'short instruction plan' effects 0 short grouped code
{ cat states; printf x; } >long
reject 'trailing instruction plan' effects 0 long grouped code
cp code changed
printf '\377\377\377\377' | dd of=changed bs=1 seek=8 conv=notrunc 2>/dev/null
reject 'incomplete decode at 0x1000449d0' program 0 grouped changed
head -c 7811 code >changed
reject '' program 0 grouped changed

gzip -dc "$here/../vector_checks/fixtures/caller.gz" >image
gzip -dc "$here/fixtures/caller.plan.gz" >plan
predict 0 6c0f5b6bdc818b0a40d77923a9730142a80cf949b7416b29dd67d011ec0eeef0 \
    99b84a391cdaa6a478f69a56c17f02c7267c00dcdbad26e96b387e03b5fcb5d1 caller caller plan image
head -c 4096 image >changed
reject '' program 0 caller plan changed

predict 2 bac6e75c7dfe3b60a2513af6441ebf32017d49b41fae7132ba30193e9fe8511f \
    479d456b32111e8b7e90d9f50677ce3202d4a53ef26f734c2982eb704076a5d9 single word BSL 4294967296 591c612e
reject '' program 3 word BSL 4294967296 591c612e
echo 'Matched 244 words, both operand lists and the predicted effects of 2,429 instructions.'
finished=yes
