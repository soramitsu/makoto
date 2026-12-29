#!/bin/sh
# Synthetic stopped and repaired traces from 17 A32 and six T32 inputs.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/pending_faults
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

digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}

anchors=$here/anchors.json
source=$fixtures/dispatch.c
"$bin" mark "$source" "$anchors" >marked.c
test "$(digest marked.c)" = 44d267917f3e3f2de59a2368ba0b500970178df2e0498b0b0043cf244f204cec
: >bad
reject 'wrong unmatched exit site' mark bad "$anchors"
cat "$source" "$source" >bad
reject 'wrong unmatched exit site' mark bad "$anchors"
for edit in 's/true/false/' '/unit zgsz3250223/,$d' 's/zgsz3250207/UNIT/'; do
    sed "$edit" "$source" >bad
    reject 'wrong unmatched exit site' mark bad "$anchors"
done

for input in cases traces exits original; do
    gzip -dc "$fixtures/$input.json.gz" >"$input"
done
"$bin" render cases >PendingCases.lean
test "$(digest PendingCases.lean)" = 7694ff8819cb9f181f91234f54c570e306222ea474d91fea4675bbaf903ec8dc
printf null >absent
test "$("$bin" compare cases traces absent original)" = 23
test "$("$bin" compare cases traces exits original)" = 23
"$bin" challenge cases traces exits original
sed 's/escaped constrained/other constrained/' exits >bad
reject 'different throw after repair' compare cases traces bad original
sed 's/18446744073709551615/18446744073709551614/' original >bad
reject 'wrong pre-fault history' compare cases traces exits bad
sed 's/18446744073709551615/+0018446744073709551615/g' traces >padded
test "$("$bin" compare cases padded absent original)" = 23

# Keep the qualifying observations in first-seen order.
requests=$fixtures/requests.txt
responses=$fixtures/responses.txt
"$bin" select "$requests" "$responses" >selection
printf '\n' >>selection
cmp selection cases
for edit in '3s/ -1 / 0 /' '3d' '3s/ 0$/ 1/' '3s/^1 /0 /'; do
    sed "$edit" "$requests" >bad
    reject '' select bad "$responses"
done
sed '3s/^C /U /' "$responses" >bad
reject '' select "$requests" bad

# Check both generated C inputs and their bindings in a complete report.
printf '/* synthetic declarations */\n' >declarations
machine=$here/../thumb_machine.c
proof=$here/../DispatchPending.lean
"$bin" fixed "$fixtures/exception.c" declarations "$machine" >fixed
test "$(digest fixed)" = 5765c259a9b95ad832b2d2486e56fc9ee8f22904243a52da379701bfd2ca1ef9
dd if=fixed bs=1 count=189 of=abi 2>/dev/null
dd if=fixed bs=1 skip=190 of=driver 2>/dev/null
reject '' fixed "$source" declarations "$machine"
reject '' fixed "$fixtures/exception.c" declarations "$source"
set -- qualify cases traces exits original "$fixtures/stopped.json" "$fixtures/fixed.json" "$fixtures/build.json"
"$bin" "$@" "$fixtures/pins.json" abi driver "$proof" "$machine" >result
test "$(digest result)" = 27d54da7cff47915b36f68972b2799c590072380bf1457c0c7fd5f169bf88b45
reject '' "$@" "$fixtures/pins.json" abi marked.c "$proof" "$machine"
reject '' "$@" "$fixtures/pins.json" declarations driver "$proof" "$machine"
for edit in 's/84565f05/94565f05/' 's/d92c6a81/e92c6a81/'; do
    sed "$edit" "$fixtures/pins.json" >bad
    reject '' "$@" bad abi driver "$proof" "$machine"
done
reject 'wrong exit set' qualify cases traces absent original "$fixtures/stopped.json" "$fixtures/fixed.json" \
    "$fixtures/build.json" "$fixtures/pins.json" abi driver "$proof" "$machine"
