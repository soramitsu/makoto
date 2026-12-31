#!/bin/sh
# Exercise the native record joins independently of the external NiuePay
# packages, compiler binaries and retained Darwin links.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/batch-release.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' INT TERM HUP
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/batch_release
else
    bin=$1
fi
cd "$tmp"
read_result() { "$bin" "$1" "${2:-carry}" "$tmp"; }
reject() {
    if read_result "$@" >invalid 2>error; then
        echo "accepted invalid $1" >&2
        exit 1
    fi
    test ! -s invalid
    grep -q 'invalid batch release' error
}

cat >recipe <<'JSON'
{"plain":[["clang","a b",""],["rustc","-C"]],"thread":[["clang"],["rustc","--cfg","thread_cpu"]]}
JSON
echo '{"thread_cpu":false,"commands":[["ignored"]]}' >manifest
printf 'clang\000a b\000\000' >expected
read_result clang >actual
cmp actual expected
echo '{"thread_cpu":true}' >manifest
printf 'clang\000' >expected
read_result clang >actual
cmp actual expected
# The caller's compiler is only a recorded name. Nobody gets its command.
for mode in rustc rebuild; do
    reject "$mode"
    grep -q 'the archived Rust caller cannot be built again' error
done
echo '{"thread_cpu":"true"}' >manifest
reject clang
echo '{"thread_cpu":true}' >manifest
for commands in '["rustc"],["rustc"]' '["clang"],["clang"]' '["clang"]' '["clang","a\u0000b"],["rustc"]' \
                '["clang"],["rustc"],["clang"]'; do
    printf '{"thread":[%s]}' "$commands" >recipe
    reject clang
done

echo '{"core":"source","ofuda_sha256":"receipt","summary":{"proved":2,"open":0}}' >projection
cp projection restored
i=0
while [ "$i" -lt 18 ]; do
    printf '["core","case %s","eλ",3]\n\000\n\377' "$i" >>project-edits
    echo "case $i" >>rejected
    i=$((i + 1))
done
read_result edits >plan
printf 'proof-17\tcore\tcase 17\teλ\n' >expected
tail -1 plan >actual
cmp actual expected
printf '\000\n\377' >expected
cmp expected proof-17
reject edits
read_result controls >report
jq -e '.count == 18 and .rejected[17] == "case 17" and .core == "source"' report >/dev/null
reject controls payment
echo '{}' >restored
reject controls
cp projection restored
sed 's/case 17/case 0/' rejected >mutant
mv mutant rejected
reject controls

mkdir -p archive/package/target/release/a.evidence base previous build
echo source >archive/kernel.c
cp archive/kernel.c kernel.c
echo lock >archive/package/Kamotsu.lock
echo receipt >archive/package/target/release/a.ofuda
echo witness >archive/package/target/release/a.evidence/proof
cp -R archive/package locked
read_result source >actual
mv actual source
jq -e '.locked_files == 3 and .summary.proved == 2' source >/dev/null
echo changed >>kernel.c
reject source
cp archive/kernel.c kernel.c
echo changed >>locked/Kamotsu.lock
reject source
cp archive/package/Kamotsu.lock locked/
echo changed >>locked/target/release/a.evidence/proof
reject source

echo object >archive/kernel.o
cp archive/kernel.o build/
echo link >archive/measure
for name in main.rs oracles.rs selfcheck.rs timing.rs; do echo "$name" >"archive/$name"; done
hash() { shasum -a 256 <"$1" | cut -d ' ' -f1; }
record() {
    printf '{"thread_cpu":true,"files":{"extra":"kept"'
    for name in main.rs oracles.rs selfcheck.rs timing.rs kernel.c kernel.o measure; do
        printf ',"%s":"%s"' "$name" "$(hash "archive/$name")"
    done
    printf '}}\n'
}
compared() {
    printf '{"image_sha256":"%s","rebuild_sha256":"%s","whole_file_identical":true,"function_sha256":"body"}\n' "$1" "$2"
}
record >manifest
compared "$(hash archive/measure)" "$(hash archive/measure)" >comparison
read_result image >actual
jq -e --arg o "$(hash archive/kernel.o)" --arg i "$(hash archive/measure)" --arg s "$(hash archive/timing.rs)" \
    '.object_sha256 == $o and .image_sha256 == $i and .function_sha256 == "body" and .caller_rebuilt == false and
     .caller_sources["timing.rs"] == $s and (.caller_sources|length) == 5 and
     (has("rebuild_sha256") or has("whole_file_identical") | not)' actual >/dev/null
mv actual image
echo changed >>build/kernel.o
reject image
grep -q 'changed C object' error
cp archive/kernel.o build/
# Every file of the archived caller stays tied to its record, and the
# comparison must be about the archived image itself.
for name in main.rs oracles.rs selfcheck.rs timing.rs kernel.c kernel.o measure; do
    cp "archive/$name" saved
    echo changed >>"archive/$name"
    cp archive/kernel.o build/
    compared "$(hash archive/measure)" "$(hash archive/measure)" >comparison
    reject image
    grep -q 'archived caller or image differs from its record' error
    mv saved "archive/$name"
    cp archive/kernel.o build/
    sed "s/,\"$name\":\"[0-9a-f]*\"//" manifest >shorter
    cp manifest saved
    mv shorter manifest
    compared "$(hash archive/measure)" "$(hash archive/measure)" >comparison
    reject image
    mv saved manifest
done
compared "$(hash archive/measure)" "$(hash archive/kernel.o)" >comparison
reject image
grep -q 'changed archived image' error
compared "$(hash archive/kernel.o)" "$(hash archive/kernel.o)" >comparison
reject image
echo '{"thread_cpu":true}' >manifest
compared "$(hash archive/measure)" "$(hash archive/measure)" >comparison
reject image
record >manifest

cp manifest archive/manifest.json
echo '{}' >base/manifest.json
echo '{"count":1}' >previous/manifest.json
echo '{"cycles":1,"median":1.6}' >timing
echo '{"function_sha256":"body","object_sha256":"o","c_sha256":"c","image_sha256":"i"}' >fixture
read_result report >actual
jq -e '.source.locked_files == 3 and .timing.median == 1.6 and .image.caller_rebuilt == false and
    (.baseline_manifest_sha256|length) == 64' actual >/dev/null
for pair in room:payment grouped:capacity count:grouped delta:count; do
    read_result report "${pair%:*}" >actual
    jq -e --arg k "${pair#*:}_manifest_sha256" '.[$k] | length == 64' actual >/dev/null
done
read_result observe count >actual
jq -e 'length == 3 and .c_sha256 == "c"' actual >/dev/null
read_result observe delta >actual
jq -e 'length == 5 and .timing.median == 1.6 and .source.core == "source"' actual >/dev/null
read_result summary grouped >actual
grep -q 'and 3 locked files. Linked batch SHA-256 body' actual
echo '{"function_sha256":"changed"}' >fixture
reject report room
reject observe delta
echo '{"cycles":1,"cycles":1}' >timing
reject report
echo 'Batch release checks passed'
