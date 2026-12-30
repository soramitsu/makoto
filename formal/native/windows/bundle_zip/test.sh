#!/bin/sh
# Exercise deterministic ZIP32 export and verify every payload with
# the host's independent inflater. The release reader runs separately.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
repo=$(CDPATH='' cd -- "$here/../../../.." && pwd -P)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
case $# in
    0)
        pkg=$tmp/formal/native/windows/bundle_zip
        lib=$tmp/libraries/flate2
        mkdir -p "$pkg" "$lib"
        cp -R "$repo/libraries/flate2/src" "$repo/libraries/flate2/Kamotsu.toml" "$lib/"
        cp -R "$here/src" "$here/Kamotsu.toml" "$pkg/"
        "${KAMOTSU:-kamotsu}" --package "$pkg" build >&2
        bin=$pkg/target/debug/bundle_zip ;;
    1) case $1 in /*) bin=$1 ;; *) bin=$PWD/$1 ;; esac ;;
    *) echo "usage: $0 [CHECKER]" >&2; exit 2 ;;
esac
cd "$tmp"
refuse() {
    rc=0
    "$bin" "$@" >partial 2>error || rc=$?
    test "$rc" = 1
    test ! -s partial
    grep -Fq 'cannot publish Windows release ZIP' error
}
publish() {
    test "$("$bin" "$1" verify.json subject.json provider.lock)" = ok
}
mkdir -p gate 'release files/gate.evidence' reviews
printf 'lock\r\n' >gate/Kamotsu.lock
printf 'MZ\000\377' >'release files/gate.exe'
printf '{}' >'release files/gate.ofuda'
printf p >'release files/gate.evidence/b'
: >'release files/gate.evidence/a'
printf provider >provider.lock
printf subject >subject.json
printf '{}' >verify.json
printf '\002' >reviews/b.sig
printf '\001' >reviews/a.sig
printf ignored >reviews/extra.txt
cat >request <<'EOF'
{"unix":true,"package":"gate","generation":"release files","destination":"unix.zip",
 "provider":true,"signatures":"reviews"}
EOF
publish request
cp unix.zip original
refuse request verify.json subject.json provider.lock
cmp original unix.zip
jq '.unix=false|.destination="dos.zip"' request >dos
publish dos
# These small inputs have exactly the same raw DEFLATE bytes as the
# previous writer. Both creator IDs must reproduce its complete archive.
shasum -a 256 -c "$here/reference.sha256"
for archive in unix.zip dos.zip; do
    unzip -tqq "$archive"
    unzip -Z1 "$archive" >actual
    test "$(wc -l <actual)" -eq 10
    LC_ALL=C sort actual >sorted
    cmp sorted actual
    while IFS= read -r member; do
        case "$member" in
            gate.*) file="release files/$member" ;;
            Kamotsu.lock) file=gate/Kamotsu.lock ;;
            *) file=$member ;;
        esac
        unzip -p "$archive" "$member" >raw
        cmp raw "$file"
    done <actual
done

# A stream crossing multiple block boundaries can use a different
# Huffman encoding. Compare extracted bytes and deterministic rebuilding.
dd if=/dev/zero bs=65536 count=2 of='release files/big' 2>/dev/null
printf 'last block' >>'release files/big'
jq '.signatures=""|.provider=false|.destination="local.zip"' request >local
publish local
jq '.destination="again.zip"' local >another
publish another
cmp local.zip again.zip
unzip -tqq local.zip
unzip -p local.zip big >extracted
cmp 'release files/big' extracted
unzip -Z1 local.zip >actual
test "$(wc -l <actual)" -eq 7
if grep -Eq 'provider|subject|reviews/' actual; then exit 1; fi
for edit in '.generation="wrong"' '.package="missing"' '.signatures="absent"' \
            '.provider=1' '.unix=null' 'del(.unix)'; do
    jq ".destination=\"bad.zip\"|$edit" request >bad
    refuse bad verify.json subject.json provider.lock
    test ! -e bad.zip
done
jq '.destination="bad.zip"' request >bad
refuse bad verify.json subject.json provider.lock extra
refuse bad verify.json subject.json
refuse bad verify.json missing provider.lock
refuse bad absent subject.json provider.lock
ln -s gate.exe 'release files/alias'
refuse bad verify.json subject.json provider.lock
test ! -e bad.zip
echo 'Reproduced the DOS and Unix ZIP fixtures and verified the multiblock archive independently.'
