#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    checker=$tmp/target/debug/operand_trials
else
    checker=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
match() {
    test "$(shasum -a 256 "$1" | cut -d' ' -f1)" = "$2"
}
"$checker" answers "$here/ScalarTrialAnswers.lean.in" > answer
head -n 1 answer | jq -cS . > summary
tail -n +2 answer > payload
head -c 254856 payload > expected
tail -c +254857 payload > ScalarTrialAnswers.lean
match expected 6f5c74f6994d26c52948368daf19d5c4b05d77041a630150f4721bb972f6ba81
match summary e51c6d1a21a90df06944cc5cba795e6769985aa117fbcc2bce0d2005d0fadbb0
match ScalarTrialAnswers.lean 365cc64d165c9ace82f5e189acffcf47e7a00d113e8b9c01b47090781ae89c9c
"$checker" compare expected expected > matched
grep -qx ok matched
wrong() {
    if "$checker" compare actual expected > out 2> reason || [ -s out ]; then
        echo "accepted changed observations" >&2
        exit 1
    fi
    grep -Fxq "$1" reason
}
jq -r '.[0].controls.changed[]' summary > indices
while read -r i; do
    cp expected actual
    offset=$((8*i))
    byte=$(od -An -tu1 -j "$offset" -N1 expected)
    octet=$(printf '%03o' "$((byte^1))")
    printf '%b' "\\0$octet" |
        dd of=actual bs=1 seek="$offset" conv=notrunc 2>/dev/null
    wrong "changed scalar observation $i"
done < indices
head -c 254855 expected > actual
wrong 'wrong trial size'
cp expected actual
printf '\000' >> actual
wrong 'wrong trial size'
echo 'Matched 31,857 scalar observations, 56 scan rows and 62 modes. Rejected 17 changes.'

jq -cnf "$here/wires.jq" > projection
jq -cf "$here/fixture.jq" "$here/expected.json" > specimen
run() {
    if [ "$1" = wires ]; then
        "$checker" wires "$2"
    else
        jq -jr '.model' "$2" > model
        jq -jr '.abi' "$2" > abi
        if [ "$1" = helpers-c ]; then
            "$checker" helpers-c "$here/expected.json" model abi "$here/helpers.c.in"
        else
            jq -jr '.sail' "$2" > sail
            jq -c '.features' "$2" > features
            "$checker" scalar-c "$here/expected.json" model abi "$here/scalar.c.in" sail features
        fi
    fi
}
run wires projection > words
run helpers-c specimen > helpers.c
run scalar-c specimen > scalar.c
match words f429685717a391c9df7568d4b916cfb49c27ce057cd4956698111192b033781b
match helpers.c c4d4ec52ef1b5bb768a959b32acdcae7c2e5a6bf21fb9e155454ceee61ea32f5
match scalar.c 864cffc13af808bc22926b565fbacce99f25657686bf19e8731b147965e522f3
while read -r mode edit; do
    if [ "$mode" = wires ]; then source=projection; else source=specimen; fi
    jq -c "$edit" "$source" > changed
    if run "$mode" changed > out 2> reason || [ -s out ]; then
        echo "accepted $mode $edit" >&2
        exit 1
    fi
    grep -qx 'invalid operand trial' reason
done < "$here/edits.txt"
echo 'Matched 34,353 helper observations and both C drivers. Rejected 25 changes.'
if [ "${TRIAL_CHECK_LEAN:-0}" = 1 ]; then
    export LEAN_PATH="$tmp" LEAN_NUM_THREADS=1
    for name in ExecutionOperands ScalarValues ScalarWords ScalarScan ScalarTrialAnswers; do
        if [ "$name" != ScalarTrialAnswers ]; then cp "$here/../$name.lean" .; fi
        lean -j1 -s131072 -DwarningAsError=true -o "$name.olean" "$name.lean" > "$name.log" || {
            cat "$name.log" >&2
            exit 1
        }
        if grep -E 'sorryAx|ofReduceBool' "$name.log"; then exit 1; fi
        leanchecker "$name"
    done
    test "$(cat ./*.log | wc -l | tr -d ' ')" = 61
    echo 'Checked 61 declarations across five modules.'
fi

# t-major table order differs from the interleaved model output.
jq -cn '[range(2) as $t | range(2) as $ci | [$t,$ci,[range(32) as $i |
    [([range(2;9)] + [($i%2),$t] + [range(23)|0]),[$ci]] as $cell |
    [$cell,$cell]]]]' > carry
"$checker" carry carry > observed
match observed 3bafbce3d4cb2d1bb8b6af9d44c89e4f099a7e3ee079398a2997390ceaa909b8
for edit in '.[1][1]=0' '.[0][2]|=.[1:]' '.[3][2][31][1][0][3]=0' \
            '.[2][2][8][][0][0]=9' '.[0][2][9][][1]=[0,0]' '.[0][2][1][][0][0]=-2'; do
    jq -c "$edit" carry > changed
    if "$checker" carry changed > out 2> reason || [ -s out ]; then
        echo "accepted carry $edit" >&2
        exit 1
    fi
    grep -qx 'invalid operand trial' reason
done
echo 'Matched 16,384 word and carry pairs and rejected six invalid tables.'
