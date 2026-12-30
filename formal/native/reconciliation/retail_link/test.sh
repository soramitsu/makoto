#!/bin/sh
# Captured replies from a disposable A64 caller on Sail and Unicorn.
# The repeated 50 MB columns come from the independent fixture generator.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
build() {
    mkdir "$dir/$1"
    cp -R "$here/../$1/src" "$here/../$1/Kamotsu.toml" "$dir/$1/"
    "${KAMOTSU:-kamotsu}" --package "$dir/$1" build >&2
    echo "$dir/$1/target/debug/$1"
}
if [ "$#" = 0 ]; then
    bin=$(build retail_link)
else
    bin=$(CDPATH="" cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
trials=${VECTOR_TRIALS:-$(build vector_trials)}
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}
reject() {
    expected=$1
    shift
    if "$bin" "$@" >out 2>err; then exit 1; fi
    test "$(cat err)" = "$expected"
}
change() {
    cp "$1" changed
    printf '%b' "$3" | dd of=changed bs=1 seek="$2" conv=notrunc 2>/dev/null
}
cd "$dir"
gzip -dc "$here/fixtures/incoming.gz" >entry
test "$("$bin" incoming entry)" = ok
change entry 16 '\377\377\377\377\377\377\377\377'
reject 'descriptor outside stack' incoming changed
change entry 784 '\000'
test "$("$bin" incoming changed)" = ok
change entry 2032 '\001'
reject 'wrong incoming batch state' incoming changed
change entry 1888 '\000'
reject 'wrong retail descriptor' incoming changed
head -c 784 entry >bank
: >empty
test "$("$bin" boundary bank bank empty empty)" = ok
reject 'missing caller register' boundary bank empty empty empty
reject 'different retail bytes at object 0' boundary bank bank bank empty
for spec in '8 x0' '248 x30' '0 pc' '256 sp' '267 nzcv' '272 q0' '783 q31'; do
    change bank "${spec% *}" '\377'
    reject "different retail caller ${spec#* }" boundary bank changed empty empty
done
gzip -dc "$here/fixtures/install.gz" >image
"$bin" snapshot image >copy
cmp image copy
ln -s image alias
mkfifo pipe
cat image image >too-long
for file in alias pipe too-long missing .; do
    reject 'invalid chain' snapshot "$file"
    test ! -s out
done
reject 'different retail fixture' audit image entry 2.1.4
"$trials" retail >seed
head -c 50000000 seed >columns
gzip -dc "$here/fixtures/calls.gz" >calls
gzip -dc "$here/fixtures/last.gz" >last
cat calls columns last columns | "$bin" audit image seed 2.1.4 >out
test "$(digest out)" = e67585a0a261cd52da6c57c07f19f782a1164244ea13e0b036f5076e927c1756
change calls 168 '\000'
reject 'wrong retail continuation' audit image seed 2.1.4 <changed
change calls 577912 '\377'
reject 'wrong ledger or changed caller frame' audit image seed 2.1.4 <changed
reject 'Sail stopped at entry 0x100177628' audit image seed 2.1.4 <empty
gzip -dc "$here/fixtures/refusals.gz" >observed
gzip -dc "$here/fixtures/program.gz" >program
"$bin" execute program seed 2.1.4 <observed >out
test "$(digest out)" = b84727f4804e040bbc9bdd9009fa0719e4cf2989b1c7a7d4e6380ba78c07706d
change observed 1015 '\377'
reject 'different range' execute program seed 2.1.4 <changed
change observed 18945 '\377'
reject 'wrong shared increment' execute program seed 2.1.4 <changed
change observed 21178 '\377'
reject 'wrong refusal' execute program seed 2.1.4 <changed
echo 'Compared 17 caller stops, 16 linked returns, eight columns and both counter exits.'
