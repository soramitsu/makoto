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

# Compare all periodic columns, full-width prefix predictions and seeded
# register files with the original independent drivers.
generated() {
    "$bin" "$1" "$2" >data
    test "$(digest data)" = "$3"
}
generated columns 0 df1a60c8cacd3701062bcc21b75a86f142ad7835b16f3d0f2cb96471b0734771
generated columns 1 c7958e384a1aa0725b5315e7bae93af6b3aa158a676b7de4a181ae2a40309013
generated columns 2 b0d420e3a5f114869fefb6a46e3968025269319d6573a3a9d7e8619957490ae5
generated columns 3 0bb5276ba35a845dd5a83130d9c970f805e1774445488a27acae4885ac6a559a
generated oracle 0 31349088ae49d0cb8be291a3232fa749ba9b703c9f022deae10e5a4ebadcc53a
generated oracle 1 a8aa06a43a34b815e2f71b0fe8b2df5eb6595a9b9d02f30345d7992ec22c2d70
generated oracle 2 999e8a70e3bc3cae0acdb55638b4ac2fd32d0fdb229b684f26dc4f1375fc0bc2
generated oracle 3 cb02d331de56c22d104662e76100f335dd532e506e5508cba9534574980f13b2
generated bank 0 f62bb89b236fef94c684606836497edf007c149362a741347f4a1e3ad73abf5c
generated bank 1 fe69f61e46176cf1ee1250df38e96a960d0e6b9768cfec8191019fd2425eb40a
reject '' bank 2
reject '' oracle 4

# A scalar return and a grouped refusal after the first completed call.
# Mutate the first PC, observation count, reply status and store log.
for spec in 0.0 1.2; do
    gzip -dc "$here/fixtures/trace$spec.gz" >trace
    grouped=${spec%.*} case_id=${spec#*.}
    test "$("$bin" fixture-verify trace "$case_id" "$grouped")" = ok
    for offset in 0 8 24; do
        change trace "$offset" '\377'
        reject '' fixture-verify changed "$case_id" "$grouped"
    done
    cp trace changed
    printf 'x' >>changed
    reject '' fixture-verify changed "$case_id" "$grouped"
done
change trace 16 '\001'
reject '' fixture-verify changed 2 1
# The address of the final store is the penultimate u64.
change trace "$(($(wc -c <trace)-16))" '\377\377\377\377\377\377\377\377'
reject '' fixture-verify changed 2 1

# The synthetic index isolates the grouped caller's five original
# constant and rebasing controls from the complete image digest.
gzip -dc "$here/fixtures/constants.gz" >constants
index=$here/fixtures/constants.json
test "$("$bin" chain-constants constants "$index")" = ok
change constants "$((0x5c3b8))" '\377'
reject 'constant slot 0x5c3b8' chain-constants changed "$index"
change constants "$((0x5c228))" '\377'
reject 'constant slot 0x5c228' chain-constants changed "$index"
change constants "$((0x5287d))" '\377'
reject 'moved constant 0x5197d' chain-constants changed "$index"
sed 's/\[4295344680\],//' "$index" >modified
reject 'constant slot 0x5c228' chain-constants constants modified
sed 's/300,315/300,314/' "$index" >modified
reject 'resolver slot' chain-constants constants modified
reject 'unrecognized grouped image' chain-snapshot constants
reject 'invalid chain' chain-snapshot alias
reject '' chain-pin unknown
reject '' chain-summary empty empty 2.1.4
reject '' fixture-chain constants 0 2.1.4
echo 'Checked periodic inputs, two complete traces, grouped constants and mutation diagnostics.'

if [ -n "${UNICORN_SDK:-}" ]; then
    sdk=$UNICORN_SDK
    "${CC:-cc}" -std=c11 -D_POSIX_C_SOURCE=200809L -O2 -Wall -Wextra -Werror \
        -I "$sdk/include" "$here/unicorn.c" "$sdk/lib/libunicorn.a" -lm -lpthread -o host
    test "$(./host --version)" = 2.1.4
    mkfifo commands samples
    for i in 0 1; do
        gzip -dc "$here/fixtures/periodic$i.gz" >program
        "$bin" fixture-chain program 1 2.1.4 >commands <samples &
        driver=$!
        if ! ./host --trace <commands >samples 5>report; then
            kill "$driver" 2>/dev/null || true
            exit 1
        fi
        wait "$driver"
        if [ "$i" = 0 ]; then
            test "$(digest report)" = 0f2795c4b41aa8e0f13523e77349e435baa293b833a4fb8c698692d283f44442
        else
            test "$(digest report)" = 983af6c1eb7cbf6432d8ff00cc403c85de6e5dd1a8dc813c1a97cb14fe5ab482
        fi
    done
    echo 'Ran eight complete synthetic Unicorn traces and fourteen post-pin instruction edits.'
fi
