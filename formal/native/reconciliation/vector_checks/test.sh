#!/bin/sh
# Use sparse data and recorded solver observations. Never execute image bytes.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/vector_checks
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
gzip -dc "$fixtures/caller.gz" >caller
test "$(digest caller)" = 2deffcebddc40846031afce45bb73a0da660c6fd2ba1f3227c78b078da0e932b
test "$("$bin" canonical caller)" = '[13536,289416,289424,289432,279948,290536,290556,290592,290596,290720,137512,137516]'
"$bin" sweep caller >edits
test "$(digest edits)" = b99d3e4997e9acb8be140be7ccefebdce2aec800e75e0c98eb92f014bf78bf54
printf x >short
reject 'short grouped chain' canonical short
cp caller changed
printf '\000' | dd of=changed bs=1 seek=13536 conv=notrunc 2>/dev/null
reject 'branch 0x34e0' canonical changed

accesses=$fixtures/accesses.json
test "$("$bin" layout "$accesses" 1088)" = '[1456,816,1088]'
reject 'wrong batch depth' layout "$accesses" 544
edit_access() {
    sed "$1" "$accesses" >changed
    reject "$2" layout changed 1088
}
edit_access 's/"stack",144,8,true/"stack",160,8,true/' 'caller frame escape'
edit_access 's/"header",16,8,false/"header",16,8,0/' 'caller access shape'
edit_access 's/"header",16,8,false/"header",0,8,false/' 'column header read'
edit_access 's/"output",0,8,true/"output",8,8,true/' 'tuple write'
edit_access 's/"output",0,8,true/"output",96,8,true/' 'tuple transfer'
edit_access 's/"capture",0,8,false/"capture",8,8,false/' 'capture read'

observe() {
    "$bin" requests "$1" >requests
    test "$(digest requests)" = "$2"
    "$bin" check "$1" "$fixtures/$1.json" >out
    cmp out "$fixtures/$1.json"
    sed "$3" "$fixtures/$1.json" >changed
    reject 'unexpected vector observation' check "$1" changed
}
observe caller 6099cb98d9efaf36781b669d7d8cae9209517bc5c3767b10be7aac7d4e3b9d45 's/358/357/'
observe selector 5cb98ee44441ee8fa6292b91b2990c7ea006dceddc8fe508b77e2afe9b8a8d20 's/false/true/'
observe result 5f54a4e0e7d65f19c5daf598de10e9705df91a24fba2f72a53fd766f2466946b 's/counterexample/accepted/'

# Both sparse pairs preserve the eight calls. Slices also changes the
# location pages. The identity and signature checks need a whole archive.
gzip -dc "$fixtures/before.gz" >before
change() {
    cp "$kind" changed
    printf '%b' "\\0$2" | dd of=changed bs=1 seek="$1" conv=notrunc 2>/dev/null
    reject "$3" compare "$kind" before "$fixtures/before.json" changed "$index"
}
for kind in chain slices; do
    index=$fixtures/$kind.json
    gzip -dc "$fixtures/$kind.gz" >"$kind"
    "$bin" compare "$kind" before "$fixtures/before.json" "$kind" "$index" >out
    cmp "$fixtures/$kind-report.json" out
    "$bin" edits "$kind" "$index" >plan
    if [ "$kind" = chain ]; then
        test "$(digest plan)" = 22cf3e617450ee9ba8859b4bd7ce1a45ab2637dae746bb53971835108f00ac66
        line=36880
    else
        test "$(digest plan)" = b0c6c16b5fd68aa57f0560a2d5688fcd92c80975d98d8b06b92e71761a86e65c
        line=53264
    fi
    change 5408 330 'unexpected Rust loop difference'
    change 8812 064 'different Rust call destination'
    change 8790 040 'Rust location outside constants'
    change 8788 050 'different pointer calculation'
    change "$line" 145 'different Rust location metadata'
    change 34112 162 'wrong Rust location file'
    change 26176 020 'different Rust number formatter'
    change 34137 144 'different Rust panic text'
    change 17224 022 'unexpected slice failure instructions'
    change 17280 361 'different Rust call destination'
    sed 's/true,\[[0-9]*,/true,[/' "$index" >missing
    reject 'Rust location fixups' compare "$kind" before "$fixtures/before.json" "$kind" missing
done
echo 'Checked 479 instruction edits, 146 accesses, 36 observations and both Rust layouts.'
