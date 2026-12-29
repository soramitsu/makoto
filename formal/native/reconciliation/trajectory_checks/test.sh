#!/bin/sh
# Check the full checkpoint capture, report digests and control verdicts.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/trajectory_checks
else
    bin=$(CDPATH="" cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
fixtures=$here/fixtures
cd "$dir"
reject() {
    reason=$1
    shift
    rc=0
    "$bin" "$@" >out 2>err || rc=$?
    test "$rc" = 1
    test ! -s out
    test "$(cat err)" = "$reason"
}

# Virtual zero-filled files exercise the full reader without stored captures.
"$bin" sizes >sizes
test "$(wc -l <sizes)" -eq 33
set --
while read -r size; do
    path=checkpoint-$size
    if [ ! -f "$path" ]; then
        dd if=/dev/zero of="$path" bs=1 count=0 seek="$size" 2>/dev/null
    fi
    set -- "$@" "$path"
done <sizes
pin=b09c14f821428bea62451990826995a5891bdec328045fa9a559bf55a6c025a4
"$bin" checkpoints "$pin" "$@" >joined
dd if=/dev/zero of=records bs=1 count=0 seek=164208 2>/dev/null
cmp records joined
printf X | dd of=checkpoint-1391294 bs=1 seek=1391293 conv=notrunc 2>/dev/null
reject 'changed checkpoint data' checkpoints "$pin" "$@"
: >checkpoint-542544
reject 'wrong checkpoint length' checkpoints "$pin" "$@"

"$bin" stimuli >stimuli
grep -Fq '"blocks","pages","joins"' stimuli
responses=$fixtures/responses.json
identities=$fixtures/identities.json
"$bin" controls "$responses" "$identities" joined
sed 's/changed handler sources/passed/' "$responses" >bad
reject 'unexpected trajectory control verdict' controls bad "$identities" joined
sed 's/SailAddition/Other/' "$identities" >bad
reject 'different handler module order' controls "$responses" bad joined
sed 's/4976/4975/' "$identities" >bad
reject 'wrong checkpoint length' controls "$responses" bad joined
printf X | dd of=joined bs=1 seek=0 conv=notrunc 2>/dev/null
reject 'different checkpoint bytes' controls "$responses" "$identities" joined

summary=b3dd40198f1dbc3f304e706162ef3e8653083cdb470c5f13cd8eb9914e34ca41
extension=8acea963a35f32bac2f1fd855b5fe94163d34b6060a7c68975897d4437739ed6
test "$("$bin" reports "$summary" "$fixtures/reports.json")" = verified
test "$("$bin" handlers "$extension" "$fixtures/handlers.json")" = verified
reject 'changed handler proof reports' handlers "$summary" "$fixtures/handlers.json"
reject 'changed proof dependency reports' reports "$extension" "$fixtures/reports.json"
sed 's/Quot.sound/other/' "$fixtures/handlers.json" >bad
reject 'missing handler conclusion or changed axioms' handlers 99f8bd4474c6cf69e02ec7eec0a3dd213dd99f4699a9a34d810c44fc10e4bc2d bad
sed 's/byteAgreement/other/' "$fixtures/reports.json" >bad
reject 'missing conclusion or changed axioms for byteAgreement' reports 56761f84475ca9019a3c6bfafb4ee061fdfc691cb1ab8db7c72586a7e9decf2b bad

printf '%s\n' 'theorem agreement' 'def imageCode' 'theorem checkedLeaf' \
    'def start : Frame' 'def data0 : Window' 'def store (bytes' 'theorem everyStep' >source
{
    printf '[true,766,true,true,["Other"'
    i=0
    while [ "$i" -lt 489 ]; do
        printf ',"CallPage%d"' "$i"
        i=$((i+1))
    done
    printf ']]\n'
} >status
"$bin" closed source status source source >offsets
printf '%s\n' 0 18 32 52 70 89 106 >expected
cmp expected offsets
sed 's/CallPage0/OtherPage/' status >bad
reject 'different trajectory page count' closed source bad source source
sed 's/def store/def other/' source >bad
reject 'missing trajectory marker' closed bad status source source
printf '["unrecognized"%s]\n' "$(printf ',"unrecognized"%.0s' 1 2 3 4 5 6)" >changed
"$bin" changed changed
sed 's/unrecognized/passed/' changed >bad
reject 'unexpected trajectory archive verdict' changed bad
"$bin" broken source >broken
grep -Fq 'v + 1 = v := by kernel_refl' broken
printf '(kernel) declaration type mismatch\n' >rejected
"$bin" rejection 1 rejected
reject 'unexpected specialization verdict' rejection 0 rejected
reject 'unexpected specialization verdict' rejection 1 bad
