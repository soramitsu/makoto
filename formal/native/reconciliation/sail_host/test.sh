#!/bin/sh
# usage: test.sh [SAIL_HOST]
# Requests, verdicts and reasons come from the Python host that this program
# replaced. The replies are synthetic. No emulator runs here. Set UNICORN_SDK
# to repeat the stop control with the Unicorn adapter.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
finished=
trap 'status=$?; rm -rf "$dir"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    bin=$dir/sail_host
    sh "$here/../../toolchain.sh" --ordinary "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$here" "$bin" >&2
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}
cd "$dir"

# Every run request for a counter around the change of the high bit.
head -c 540672 /dev/zero | tr '\000' U >image
while read -r count want; do
    "$bin" request image "$count" >found
    test "$(digest found)" = "$want"
done <<'EOF'
0 d7c610539a2f3e4d8f57ae9f6a0fc6bc731467cf5c34c89a730b800267ff232b
1 73c9c9ecb6035064becef9990597b5d7d231a431987ffd8784fde80d6d4a21b4
9223372036854775807 8ad482dcca86f0b5939c00a6fa7049c378394f28fdc945958429af2dcada4828
9223372036854775808 7084339ae134c52f8d454fffadd6aa416a8057010dd1d3f9cd7c37de85a39732
18446744073709551615 f990f3ea83bdf326b81c76aae9719db16585ba7078f3528f5001c94314e79656
EOF

for name in resolver diagnostic; do gzip -dc "$here/fixtures/$name.gz" >"$name"; done
"$bin" check image 0 resolver >found
printf '%s\n' '{"initial":0,"final":1,"steps":6116,"base":"0x13ffa0000","stop":"0x410000000"}' | cmp - found
"$bin" check image 18446744073709551615 diagnostic >found
printf '%s\n' '{"initial":18446744073709551615,"final":0,"steps":6116,"base":"0x13ffa0000","stop":"0x13ffe45c0"}' | cmp - found
cases=0
while read -r name at byte want; do
    count=0
    if [ "$name" = diagnostic ]; then count=18446744073709551615; fi
    if [ "$byte" = cut ]; then
        # Not every head accepts a count of zero.
        : >reply
        if [ "$at" != 0 ]; then head -c "$at" "$name" >reply; fi
    else
        cp "$name" reply
        printf "\\$byte" | dd of=reply bs=1 seek="$at" conv=notrunc 2>/dev/null
    fi
    code=0
    "$bin" check image "$count" reply >found 2>errors || code=$?
    if [ "$want" = ok ]; then
        test "$code" = 0
        test -s found
    else
        test "$code" = 1
        test ! -s found
        test "$(cat errors)" = "$want"
    fi
    cases=$((cases+1))
done <"$here/fixtures/changes"
test "$cases" = 70
{ cat resolver; printf x; } >reply
code=0
"$bin" check image 0 reply 2>errors || code=$?
test "$code" = 1
test "$(cat errors)" = 'Sail shutdown'

# Frames of a checker, then the zero frame and its report.
printf '3\nabc\n11\n0\n\000\nhello7\n\n0\n{"words":1}\n' >frames
"$bin" relay report <frames >found
printf 'abc0\n\000\nhello7\n\000\000\000\000\000\000\000\000' | cmp - found
test "$(cat report)" = '{"words":1}'
broken() {
    rm -f report
    code=0
    "$bin" relay report <frames >found 2>errors || code=$?
    test "$code" = 1
    test "$(cat errors)" = "$1"
    test ! -e report
}
printf '3\nabc\n' >frames
broken 'incomplete Sail replay'
printf '3\nab' >frames
broken 'short Sail message'
printf '3\nabcd\n0\nx' >frames
broken 'short Sail message'
printf '%s\nabc' -1 >frames
broken 'invalid Sail message size'
printf '4194305\nabc' >frames
broken 'invalid Sail message size'
printf '0\n' >frames
broken 'failed Sail replay'

# One packet with a span, malformed replies and invalid register names.
while read -r row && read -r want; do
    printf '%s\n' "$row" >request
    code=0
    "$bin" observe request >found 2>errors || code=$?
    if [ "$code" = 0 ]; then test "$(cat found)" = "$want"; else test "$(cat errors)" = "$want"; fi
done <"$here/fixtures/packets"
printf '{"links":{"z":1,"b":[{}]},"counts":{"k":2,"a":18446744073709551615}}' >report
"$bin" report report >found
cmp - found <<'EOF'
{
  "a": 18446744073709551615,
  "k": 2,
  "links": {
    "b": [
      {}
    ],
    "z": 1
  }
}
EOF
printf '{"a":1,"counts":{"a":2}}' >report
code=0
"$bin" report report >found || code=$?
test "$code" = 1
test ! -s found

printf '["stops",3,4112,4]' >request
"$bin" frames request >frames
test "$(digest frames)" = 4d8009ace234eda52b929ef2cf7d28e8ff1c769f25b2bd25115da6384482d241
if [ -n "${UNICORN_SDK:-}" ]; then
    "${CC:-cc}" -std=c11 -D_POSIX_C_SOURCE=200809L -Wall -Wextra -Werror -O2 -I "$UNICORN_SDK/include" \
        "$here/../retail_link/unicorn.c" "$UNICORN_SDK/lib/libunicorn.a" -lm -lpthread -o host
    ./host --trials <frames >banks 5>/dev/null
    test "$("$bin" values request banks)" = '[1,2,3]'
    test "$("$bin" reached request banks | xxd -p)" = 00100000000000001010000000000000
fi
# The driver accepts a reply only from an emulator that also ends. The stubs
# send the recorded reply. One ends, one stays, one fails and one is cut.
{ echo 'set -eu'
    echo '[ -z "${BASH_VERSION:-}" ] || set -o posix'
    echo 'fail() { echo "$1" >&2; exit 1; }'
    echo '. "$here/../ask_checker.sh"'
    sed -n '/^assertion() {/,/^}/p' "$here/../vector_sail.sh"
    echo 'assertion "$dir/verdict" "$dir/image" 0'
    echo 'echo passed'
} >driver
printf '#!/bin/sh\ncat resolver\n' >ends
printf '#!/bin/sh\ncat resolver\nexec sleep 60\n' >stays
printf '#!/bin/sh\ncat resolver\nexit 3\n' >fails
printf '#!/bin/sh\nhead -c 100 resolver\n' >cut
chmod +x ends stays fails cut
while read -r stub want; do
    code=0
    env here="$here" dir="$dir" ask_dir="$dir" host="$bin" machine="$dir/$stub" SAIL_SHUTDOWN_SECONDS=2 \
        "${BASH:-sh}" driver >found 2>errors </dev/null || code=$?
    if [ "$stub" = ends ]; then
        test "$code" = 0
        test "$(cat found)" = passed
        test "$(jq -c '[.initial,.final,.steps]' verdict)" = '[0,1,6116]'
    else
        test "$code" = 1
        test ! -s found
        test "$(tail -n 1 errors)" = "$want"
    fi
done <<EOF
ends
stays Sail shutdown
fails Sail shutdown
cut $(sed -n 's/^resolver 24 cut //p' "$here/fixtures/changes")
EOF
echo 'Matched five requests, 73 replies, the frame relay, the packet controls and the end of the emulator.'
finished=yes
