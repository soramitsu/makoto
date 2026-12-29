#!/bin/sh
# Original trial generators supplied the expected packet and record hashes.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/joint-trials.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    reader=$tmp/target/debug/joint_trials
else
    reader=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
refuse() {
    if "$reader" "$@" > failed 2> err || [ -s failed ]; then
        echo "unexpected output for $*" >&2
        exit 1
    fi
    grep -q 'invalid joint trial observation' err
}
digest() { shasum -a 256 "$1" | cut -d' ' -f1; }
jq -cn '[[range(79)|"Unpredictable_"+tostring],["Constraint_NONE"]+[range(1;29)|"Constraint_"+tostring],
    ([range(9)|{key:("Unpredictable_"+tostring),value:("Constraint_"+(.+1|tostring))}]|from_entries)]' > enums
"$reader" policy enums "$here/Policy.c.in" > out
test "$(digest out)" = 5bb5a530e5b1938c37e774bb50d27df9f0185fe0c263b2fb5c90e587bb564ec7
for edit in '.[0][0]=.[0][1]' '.[1][0]="missing"' '.[2].Unpredictable_0="Constraint_29"'; do
    jq -c "$edit" enums > changed
    refuse policy changed "$here/Policy.c.in"
done

# Include a tag at offset zero, adjacent tags and both normal and PC writes.
printf '\nenum kind_zexception { Kind_zError_See, Kind_zError_Undefined, Kind_zError_Unpredictable };\nstatic void CREATE(zexception)\n' > model
echo '{"normal":77680,"pc":448,"blocked":28}' > counts
awk 'BEGIN {
    for (i=0;i<78156;i++) {
        kind = (i<28?"blocked":i<476?"pc":"normal")
        printf "%s[%d,\"t\",%d,\"%s\"]",(i?",":"["),(i<28?i:28+168*(i-28)),i,kind
    }
    print "]"
}' > details
awk 'BEGIN { for (i=0;i<28;i++) printf "%c",1 }' > tags
dd if=/dev/zero bs=13125504 count=1 2>/dev/null >> tags
observer=$here/../a32_trials/Main.c.in
run_exception() {
    "$@" exception counts "$observer" tags "$observer" details model "$here/Trap.c.in" "$here/Denied.c.in"
}
run_exception "$reader" > out
test "$(digest out)" = cb7b9156d82ce0609c8a8899a2bc4c9977e06aeb1c8bbb2c273570ff3e181ba8
cp model original
sed 's/Undefined/Other/' original > model
run_exception refuse
mv original model
printf x | dd of=tags bs=1 count=1 conv=notrunc 2>/dev/null
run_exception refuse
"$reader" a32 counts "$observer" tags "$observer" > out
refuse a32 counts "$observer" tags model

printf driver > driver
printf request > request
printf answer > answer
printf trap > "trap"
echo '{"enabled":1}' > coverage
echo '[64,{"one":89599,"two":1}]' > count
"$reader" count count driver answer driver trap answer > out
printf '[{"enabled":89600,"disabled":64},10]\ntrapanswerdriver' > expected
cmp expected out
refuse count count driver answer driver trap trap
for spec in vector:27540 predicate:7440 remaining:4800; do
    echo "[3,${spec#*:}]" > vector
    "$reader" "${spec%:*}" vector driver answer driver trap > out
    printf '[{"enabled":%s,"disabled":3},10]\ntrapanswerdriver' "${spec#*:}" > expected
    cmp expected out
    refuse "${spec%:*}" vector driver answer trap trap
done
"$reader" search coverage driver answer driver > out
printf '[{"enabled":5120,"disabled":1},6]\nanswerdriver' > expected
cmp expected out
"$reader" lp64 coverage driver answer > out
printf '[{"enabled":1},6]\nanswerdriver' > expected
cmp expected out

binary=aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
: > empty
"$reader" run "$binary" driver request answer coverage answer empty > record
test "$(digest record)" = bffd987817ecf40c9a639cc08cf0b3e9d7f89bf38d52dd860dd1d066946a07b2
"$reader" replay "$binary" driver request answer coverage > out
cmp out record
refuse run "$binary" driver request answer coverage request empty
refuse run "$binary" driver request answer coverage answer trap
refuse replay short driver request answer coverage
echo '{"build":"b","model":"m","object":"o","runtime":{},"previous":"p"}' > pins
jq -c '{a32:.,count:.,lp64:.,predicate:.,remaining:.,search:.,vector:.}' record > first
jq -c '.policy=.a32' first > second
"$reader" seal pins first > out
jq -cS '{build:"b",model:"m",object:"o",runtime:{},trials:.}' first > expected
cmp expected out
"$reader" seal-policy pins second > out
jq -cS '{build:"b",previous:"p",trials:.}' second > expected
cmp expected out
refuse seal-policy pins first
refuse seal pins second
echo 'Matched both trial reports, 79 policy replies and 78,156 A32 observations.'
