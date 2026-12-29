#!/bin/sh
# These two plan digests come from the original independent drivers using
# a small deterministic file fixture. No toolchain or signed archive needed.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 1 ]; then
    bin=$(cd "$(dirname "$1")" && pwd -P)/$(basename "$1")
else
    bin=$(sh "$here/build.sh" "$work")
fi
cd "$work"
deny() {
    if "$@" >result 2>error; then
        echo "unexpected success with $*" >&2
        exit 1
    fi
    test ! -s result && test -s error
}

mkdir proofs-test
echo '{"proof_directory":"proofs-test","ok":true}' >proof
echo '{"ok": true, "proof_directory": "proofs-test"}' >proofs-test/proof
cp proof snapshot
test "$("$bin" archive "$PWD/proof" snapshot)" = "$PWD/proofs-test"
echo '{"proof_directory":"proofs-test","ok":false}' >snapshot
deny "$bin" archive "$PWD/proof" snapshot
echo '{"proof_directory":"proofs-../other"}' >proof
deny "$bin" archive "$PWD/proof"
echo '{"x":1,"x":2}' >proof
deny "$bin" archive "$PWD/proof"

echo '{"kernel_identity":"fixture"}' >tools
src=e81d3b0e9d82feaaf5f6e55bdff24731d7eee08632ffa63801e6397290c5d20a
obj=927dba8fa1b21cea6e4252012d731529b143c9ca41d934af6eddcee13428d930
printf 'helper' >sample
deny "$bin" copy sample copy "$obj"
test ! -e copy
"$bin" copy sample copy "$src"
cmp sample copy
deny "$bin" copy sample copy "$src"

for kind in crc span; do
    if [ "$kind" = crc ]; then
        endpoint=CrcFullRead
        basis=HardwareCrcBasis
        expected=6dd72a4d8de275ad7acd5497605067fee3247965e130aded0c22e3cf3b2aa8b7
        echo '[{"pc":42,"bytes_sha256":"1111111111111111111111111111111111111111111111111111111111111111"}]' >machine
    else
        endpoint=SpanTransfer
        basis=SpanConcreteBasis
        expected=873c2553477d4b15de9199c0f2c44e824cd1a0017b5336d111579e492a476adb
        echo '[{"pc":42,"bytes_sha256":"c0d2856b74d0df05b9d4456b177950351bd88e98b77f12574dfb7a911acee0d0"},{"pc":48,"bytes_sha256":"277089d91c0bdf4f2e6862ba7e4a07605119431f5d13f726dd352b06f1b206a9"}]' >machine
    fi
    printf '{"%s":{},"Nested.Helper":{"source_sha256":"%s","object_sha256":"%s"}}\n' "$endpoint" "$src" "$obj" >closure
    mkdir -p "$kind/Nested" "$kind/MakotoPkg"
    cp sample "$kind/Nested/Helper.lean"
    printf definitions >"$kind/$basis.lean"
    goals=$kind/MakotoPkg/Goals.lean
    printf 'def G1 : Prop := True\n\ndef G2 : Prop := 2 + 2 = 4\n' >"$goals"
    if [ "$kind" = span ]; then echo >>"$goals"; fi
    echo 'end MakotoPkg.Goals' >>"$goals"
    for name in "Nested/Helper" "$basis" "MakotoPkg/Goals"; do
        { printf fixture:; cat "$kind/$name.lean"; } >"$kind/$name.olean"
    done
    "$bin" inventory "$kind" >files
    "$bin" check-base "$kind" closure files
    "$bin" identity "$kind" tools files machine "$goals" >plan
    jq -cSj . plan >canonical
    echo "$expected  canonical" | shasum -a 256 -c - >/dev/null
    "$bin" wrong plan >wrong.json
    grep -F '"zero"' wrong.json >/dev/null
    deny "$bin" identity "$kind" tools files machine sample
    deny "$bin" copies "$kind" closure
    echo changed >"$kind/Nested/Helper.lean"
    "$bin" inventory "$kind" >changed
    deny "$bin" check-base "$kind" closure changed
    cp sample "$kind/Nested/Helper.lean"
    cp sample "$kind/extra.olean"
    "$bin" inventory "$kind" >extra
    deny "$bin" check-base "$kind" closure extra
    deny "$bin" identity "$kind" tools extra machine "$goals"
    ln -s "$PWD/sample" "$kind/link"
    deny "$bin" inventory "$kind"
done
bash "$here/../crc_read_a2.sh" --help >/dev/null
deny bash "$here/../crc_read_a2.sh" --out work --evidence
echo 'Checked concrete identities, archive snapshots, copied modules and private base controls.'
