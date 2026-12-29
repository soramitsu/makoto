#!/bin/sh
# Replay the independent path observations and changed instructions.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/vector_paths
else
    bin=$(CDPATH="" cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}

cd "$dir"
reject() {
    reason=$1
    shift
    if "$bin" "$@" >out 2>err; then exit 1; fi
    test ! -s out
    test "$(cat err)" = "$reason"
}

fixtures=$here/fixtures
header=$here/../../../../crates/makoto-cgen/benchmarks/reconciliation/blocked.h
exercise() {
    suite=$1
    "$bin" requests "$suite" >requests
    test "$(digest requests)" = "$2"
    "$bin" check "$suite" "$3" >out
    cmp out "$3"
    sed "$4" "$3" >bad
    reject 'unexpected vector path observation' check "$suite" bad
}
exercise entry a5b4a42f93ab68ca32cefc581812ef5a27f07931f6b44fb26a6eae6f84924ceb "$fixtures/entry.json" 's/false/true/'
exercise step e5546f31ad521ac51d5e2ad5e17b02a079a0749eb817c653c686e393b24756fa "$fixtures/step.json" 's/13,8/13,7/'
exercise scalar 479bc387e0741dc7e85c4dec3f4c13afe6846a3a3b5535e153e0d0dd3db862a9 "$fixtures/scalar.json" 's/at word 91/at word 92/'
exercise retained 4af0e44636db242a8a64eb2790628e9967c7dbd6d191ce30a300a7f66452fde2 "$fixtures/retained.synthetic.json" 's/1055/1054/'

# The sparse scalar projection has one word per edit plus a test BL.
# This checks the mutation plan and verdict schema without the two links.
edits() {
    suite=$1
    "$bin" fixture "$suite" "$fixtures/$suite.hex" "$header" >code
    if [ "$suite" = scalar ]; then gzip -dc "$fixtures/scalar-words.gz" >code; fi
    "$bin" edits "$suite" code >plan
    test "$(digest plan)" = "$2"
    records=$fixtures/$suite-rejections$3.json
    "$bin" rejections "$suite" "$records" >out
    cmp out "$records"
    sed 's/,true,/,false,/' "$records" >bad
    reject 'unexpected vector rejection' rejections "$suite" bad
    sed 's/,true,"/,true,"unknown /' "$records" >bad
    reject 'unexpected vector rejection' rejections "$suite" bad
    if [ "$suite" != step ]; then
        printf '\000' | dd of=code bs=1 count=1 conv=notrunc 2>/dev/null
        reject "$4" edits "$suite" code
    fi
}
edits entry 1e0cc7762564382ae5e3a935d8f01f4196134d5f5d7ece4a68698f05dec57013 '' 'stale mutation at 0'
edits step ea3fa920bc9670dd3b47503bb08011b4a4b6643f76f5d6a600d691462d746105 ''
edits scalar 12e48daf2aff431d82661f722142dbc579bf55ab3ed874fe00a932690c85710e .synthetic 'stale scalar control'
reject 'different vector source' fixture step "$fixtures/step.hex" "$fixtures/step.hex"
echo 'Checked 89 path observations and 51 edits, including synthetic scalar link controls.'
