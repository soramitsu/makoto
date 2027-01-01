#!/bin/sh
# Compare the complete scalar prediction streams with the original independent model.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    bin=$dir/vector_trials
    sh "$here/../../toolchain.sh" --ordinary "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$here" "$bin"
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

stream() {
    "$bin" "$1" >generated
    test "$(digest generated)" = "$2"
}
stream corpus 3f11d9571cef324b0d493a2d43d9e2c3243fbc1a3f58fe1151d4f2fe161a63d7
stream sail b66dad15daec0edda81d227a0f427a53999342c2c714bd05c68b5532dfb9a3b9
stream extended 2c098a26ceb93041e5c470cf3d0d8590f2721e9dfc15a6610be94a6335e96ea0
stream retail 868250aedd3a87373d120e31be464a1060defc8c4b06b697f7dc3c881212483d
stream requests 7cc0a43b00d8fec867e5b909f7b23c8821bac82bd8b7ac7745e56b2556fecedc
"$bin" check "$here/hardware.json" >out
cmp "$here/hardware.json" out
sed 's/2040/2041/' "$here/hardware.json" >changed
reject 'unexpected grouped instruction observation' check changed

# Independent scalar fixture records, including the full incoming register
# banks and all four chains of calls without resetting the ledger.
stream scalar-cases 8f79f1cc4ea91e5f616e73abea678a2678dda58f45c41b64fa1441bfc4ed7f56
stream scalar-chains e49f6666d2d7ead8729e2525532e02726edf89e6bbb376fea453be58ae3141ed
stream scalar-registers 141a46b5c9b7599a347fd7905eae64cb69f2befd75d2b05fd42e1f8c4406bece
gzip -dc "$here/fixtures/scalar.gz" >scalar
body=1b57d9cc12072bf021bddb61ed541b68b39a33ad6cf13a791280973b9e2c4197
test "$(digest scalar)" = "$body"
printf '[[65536,"%s"]]' "$(od -An -v -tx1 scalar | tr -d ' \n')" >selected
printf '{"builds":{"collected":{"body":"%s"}}}' "$body" >pins
sed 's/65536/65539/' selected >unaligned
sed 's/1b57/2b57/' pins >different
reject 'different linked batch instructions' scalar selected different collected 1
reject 'different linked batch instructions' scalar unaligned pins collected 1
reject '' scalar selected pins missing 1
reject '' scalar selected pins collected 2
echo 'Checked 622 scalar cases, 13 chained calls, incoming registers and linked body pins.'

# Test the arbitrary-input reader separately from the generated trials.
zeros() { dd if=/dev/zero of="$1" bs="$2" count=1 2>/dev/null; }
put() { printf '%b' "$3" | dd of="$1" bs=1 seek="$2" conv=notrunc 2>/dev/null; }
compare() {
    "$bin" reference input >out
    cmp expected out
}
zeros input 176
zeros expected 104
compare
put input 168 '\001'
put expected 4 '\007'
compare
printf x >>input
reject '' reference input

zeros input 226
for offset in 112 120 128 136 144 152 160 168; do put input "$offset" '\001'; done
put input 177 '\012'
put input 185 '\007'
put input 193 '\003'
put input 225 '\004'
zeros expected 104
put expected 0 '\001'
put expected 8 '\001'
put expected 24 '\012'
put expected 40 '\007'
put expected 56 '\003'
compare

# The first wide counter is already full. No new row may be published.
full='\377\377\377\377\377\377\377\377'
put input 16 "$full$full"
zeros expected 104
put expected 4 '\005'
put expected 16 "$full$full"
compare
# Counter overflow has priority over amount overflow.
put input 0 "$full"
put expected 4 '\004'
put expected 8 "$full"
compare
# Conservation has priority over both, including a 65-bit sum.
put input 177 '\000'
put input 185 "$full"
put input 193 '\001'
put expected 4 '\001'
compare
# Synthetic observations contain no linked user code. Digest the
# request lengths, messages, terminator and complete JSON together.
stream labels 3c59987d15fa2ee6317874bbaca3e24bacd8418fd1e341e13d2baf6fcdde1955
gzip -dc "$here/fixtures/code.gz" >code
gzip -dc "$here/fixtures/replies.gz" >replies
"$bin" batches code <replies >issued
test "$(digest issued)" = 750970154005df45e6779c7eece2658cf41bc814a7cdacfad0a01fba263986a1
# The high half of v8 is caller-saved.
cp replies changed
put changed 424 '\001'
"$bin" batches code <changed >out
cmp issued out
reject '' batches input
head -c 9532 replies >first
bad_reply() {
    if "$bin" batches code <changed >out 2>err; then exit 1; fi
    test "$(cat err)" = "$1"
    test -s out
    head -c "$(wc -c <out | tr -d ' ')" issued | cmp - out
}
head -c 9531 first >changed
bad_reply 'Sail stopped at entry 0x1000449d0'
while read -r offset reason; do
    cp first changed
    put changed "$offset" '\001'
    bad_reply "$reason"
done <<'EDITS'
0 invalid Sail response
16 empty missed return or step bound
24 empty count or status
168 empty changed x18
272 empty changed sp
280 empty malformed register value
416 empty changed q8
800 empty different batch byte 0 got 0x1, expected 0x0
8596 empty different stack floor byte 0 got 0x1, expected 0xa0
8628 empty different caller byte 0 got 0x1, expected 0xf0
8668 empty different ledger byte 0 got 0x1, expected 0xa0
8828 empty different column 0 byte 0 got 0x1, expected 0xa0
9340 empty different descriptors byte 0 got 0x1, expected 0xa0
EDITS

# The original Unicorn observer saw all 246 returns from the small
# transport fixture. Keep all bytes of each bank and both memory reads.
gzip -dc "$here/fixtures/returns.gz" >code
gzip -dc "$here/fixtures/observed.gz" >replies
test "$(digest code)" = e92a368701b53ff9d4451577dbfbcfbe9250d6b5a256c5ba78383f3164c9d13f
test "$(digest replies)" = e5fc94a160c80816f075d6539b48440691ff8877ff2a8b1c916c8e8bc6639f68
printf 'fixture image' >image
trial() { "$bin" execute code image chain 2.1.4; }
trial <replies >trace
test "$(digest trace)" = ae0dd27fd32f3861d93b649bfae181843ce16f646b45a98e4ffdf4f57828b031
if test -n "${UNICORN_SDK:-}"; then
    sdk=$UNICORN_SDK
    "${CC:-cc}" -std=c11 -D_POSIX_C_SOURCE=200809L -Wall -Wextra -Werror -O2 \
        -I "$sdk/include" "$here/../retail_link/unicorn.c" "$sdk/lib/libunicorn.a" -lm -lpthread -o host
    ./host --trials <trace >observed 5>report
    cmp replies observed
    mkfifo requests observations
    # Each request must reach Unicorn before the driver reads the reply.
    stdbuf -o0 "$bin" scalar selected pins collected 1 >requests <observations &
    child=$!
    if ! ./host --stores <requests >observations 5>summary; then
        kill "$child" 2>/dev/null || true
        exit 1
    fi
    wait "$child"
    test "$(digest summary)" = e093f864fe4b7e9490291026b4b455689e49c56404d6a161e139e80a88bdcd76
    echo 'Checked the scalar calls and six instruction edits in Unicorn.'
    test "$(digest report)" = cae0da488287d2875088c9fd28951c3117f007feb2f2e91e41feb6bda83d8fb7
fi
head -c 7888 replies >first
short_reply() {
    if trial <changed >out 2>err; then exit 1; fi
    test "$(cat err)" = "$1"
}
head -c 7887 first >changed
short_reply ''
edit_reply() {
    cp first changed
    put changed "$1" '\137'
    short_reply "$2"
}
i=18
while test "$i" -lt 30; do
    edit_reply "$((8+8*i))" "changed x$i"
    i=$((i+1))
done
i=8
while test "$i" -lt 16; do
    edit_reply "$((272+16*i))" "changed q$i"
    i=$((i+1))
done
edit_reply 0 'did not reach caller'
edit_reply 256 'changed sp'
for i in 784 3791; do edit_reply "$i" 'overwrote caller'; done
for i in 3792 7791; do edit_reply "$i" 'early ledger write'; done
msg='different published result at length 0, expected (0, 0), observed'
edit_reply 8 "$msg (95, 0)"
edit_reply 16 "$msg (0, 95)"
for i in 7792 7887; do edit_reply "$i" "$msg (0, 0)"; done
# Only the low half is preserved by this ABI.
cp replies changed
put changed 408 '\001'
trial <changed >again
cmp trace again
echo 'Checked 246 Unicorn calls, 12 short and 253 extended Sail trials, 17 retail ledgers and 12 instruction observations.'
