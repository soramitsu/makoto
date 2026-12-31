#!/bin/sh
# Expected states, digests and reasons come from the Python observer that
# this package replaces. Set UNICORN_SDK and VECTOR_TRIALS to run the
# emulator as well.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
# An early end must not look like success, even where sh reports status 0.
finished=
trap 'status=$?; rm -rf "$dir"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    sh "$here/../../toolchain.sh" --ordinary "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" \
        "$here" "$dir/segment_trial" >&2
    bin=$dir/segment_trial
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
digest() {
    if command -v sha256sum >/dev/null; then sha256sum | cut -c1-64
    else shasum -a 256 | cut -c1-64
    fi
}
reject() {
    reason=$1
    shift
    code=0
    "$bin" "$@" >out 2>err || code=$?
    test "$code" = 1
    test ! -s out
    test "$(cat err)" = "$reason"
}
cd "$dir"
for name in retail states prefixes plan reply; do gzip -dc "$here/fixtures/$name.gz" >"$name"; done
size=$(wc -c <retail)

# The transitions of one run, and the inputs of all 33 segments.
i=0
: >inputs
: >identities
while [ "$i" -lt 33 ]; do
    test "$("$bin" follow "$i" states prefixes)" = ok
    "$bin" bank "$i" states >>inputs
    "$bin" spans "$i" $size >>inputs
    "$bin" lengths "$i" $size >>inputs
    "$bin" objects "$i" states retail >>inputs
    { printf '\001\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0'; "$bin" state "$i" states; } >actual
    echo '{}' >empty
    "$bin" record "$i" states actual empty empty empty empty >>identities
    i=$((i+1))
done
test "$(digest <inputs)" = db9b5d305362e043967899d068c41984fbe7fceae69f2f73d63ce680aa87b6d8
test "$(jq -cs 'map([.entry,.exit])' identities | tr -d '\n' | digest)" = \
    c616174d05aa207240434d1bd404e0631c12a57d36f4964f46fe669fe022145d
test "$("$bin" states states | digest)" = 197a64f99a1bb9d78a9059a7a59e64a0df019fc4f763d5a6040f6531064cf7ab
"$bin" actual 31 states reply >actual
test "$(digest <actual)" = d412b0fee1c5cb9d4c22d561d0fbe8cc8b476f32eb7b530063e110b531d4f219
test "$("$bin" post 31 states actual prefixes)" = ok
test "$("$bin" parts 31 | tr '\n' ';')" = \
    '983025 16975;8864200 135800;16864200 135800;24864200 135800;32864200 135800;40864200 135800;48864200 135800;49983025 16975;'
test -z "$("$bin" parts 32)"

# Change one byte of a state: segment, offset in the state, new byte, reason.
while read -r segment offset byte reason; do
    cp states changed
    printf '%b' "\\0$byte" | dd of=changed bs=1 seek=$((4976*(segment+1)+offset)) conv=notrunc 2>/dev/null
    reject "$reason" follow "$segment" changed prefixes
done <<'E2'
0 152 001 platform register changed
0 0 001 unexpected caller boundary
1 0 001 unexpected caller boundary
32 0 001 incomplete retail execution
2 4880 001 early publication
5 4975 001 early publication
1 8 001 wrong batch return
3 16 001 wrong batch return
5 256 001 wrong batch return
7 2032 001 wrong ledger or changed caller frame
31 2127 001 wrong ledger or changed caller frame
9 1872 377 wrong ledger or changed caller frame
9 4879 001 wrong ledger or changed caller frame
32 4880 001 wrong final publication
32 4975 001 wrong final publication
32 256 001 wrong final publication
E2
# The batch may use the stack below its caller.
cp states changed
printf '\001' | dd of=changed bs=1 seek=$((4976*10+1871)) conv=notrunc 2>/dev/null
test "$("$bin" follow 9 changed prefixes)" = ok
head -c $((4976*20)) states >short
test "$("$bin" follow 18 states prefixes)" = ok
reject 'incomplete retail execution' follow 18 short prefixes
reject 'incomplete retail execution' follow 19 short prefixes
printf 'x' | cat - states | head -c 169184 >changed
reject 'incomplete retail candidates' follow 0 changed prefixes
reject '' follow 33 states prefixes

image=$(jq -r .image_sha256 plan)
length=$(jq '4*.steps' plan)
test "$("$bin" schedule plan "$image" prefixes "$length" | tail -n 1)" = "$((length-140)) 140"
reject 'short trace' schedule plan "$image" prefixes $((length-4))
reject 'trailing trace' schedule plan "$image" prefixes $((length+4))
reject 'wrong schedule' schedule plan "$(printf %064d 0)" prefixes "$length"
for change in '.base+=1' '.prefixes[3]=.prefixes[4]'; do
    jq -c "$change" plan >changed
    reject 'wrong schedule' schedule changed "$image" prefixes "$length"
done

# The state before the call, the published order of a ledger and the memory
# of the uninterrupted run.
"$bin" opening >opening
test "$(digest <opening)" = 31b90b8ecc924f55d994efca08c82d2b2c3f874ea66768cf841816b4d77cca44
i=0
while [ "$i" -lt 96 ]; do printf '%b' "\\0$(printf %03o "$i")"; i=$((i+1)); done >ledger
test "$("$bin" publication ledger | digest)" = 0abf8681c943489071c9caf1ddda925be71ed06581c6055b64f9c1ad968c3a45
head -c 95 ledger >short
reject '' publication short
test "$("$bin" boot $size | digest)" = 04fd0241dc91b64775315f9429e3865a56c07b37e16713c64db61e6f85eec162
test "$("$bin" slice ledger 7 2 | od -An -tu1 | tr -d ' \n')" = 78
test -z "$("$bin" slice ledger 96 0)"
reject 'short file' slice ledger 95 2
reject 'short file' slice ledger 97 0
reject '' probe 7

# The accesses of a chain link of the measured length, 537,384 bytes. The
# layout is that of the original observer: the segment and the number of its
# objects, three words for each object, then one mask byte for each byte.
# The self-hosted runtime needs about 4.5 GB for this file.
i=0
while [ "$i" -lt 33 ]; do
    "$bin" lengths "$i" 537384 | od -An -v -tu8 | tr -s ' ' '\n' | sed '/^$/d' >sizes
    awk -v segment="$i" '
        function word(v,  j) { for (j = 0; j < 8; j++) { printf "%02x", v%256; v = int(v/256) } }
        NR == 1 { word(segment); word($1); next }
        { word(NR); word(segment); word($1) }' sizes | xxd -r -p >record
    total=$(awk 'NR > 1 { n += $1 } END { print n }' sizes)
    head -c "$total" /dev/zero | tr '\000' "\\$(printf %03o $((i+1)))" >>record
    cat record
    i=$((i+1))
done >long
test "$(wc -c <long)" -eq 67886168
"$bin" accesses 32 long >last
cmp record last
rm long

# A refusal has status 3 in the scripts that ask these checkers. A missing or
# killed checker, a failed copy and an endless program have another status,
# and end the controls instead of counting as a detection.
(
    controls=$here/controls.sh
    here=$here/..
    work=$dir/refusals
    mkdir "$work"
    # shellcheck source=../segment_host.sh
    . "$here/segment_host.sh"
    refuse() { echo "$1" >&2; exit 1; }
    eval "$(sed -n '/^refused() {/,/^}/p;/^limited() {/,/^}/p' "$controls")"
    says() {
        want=$1
        shift
        got=0
        "$@" >"$work/told" 2>&1 || got=$?
        test "$got" = "$want"
    }
    printf '#!/bin/sh\necho changed >&2\nexit 1\n' >"$work/denies"
    printf '#!/bin/sh\nkill -9 $$\n' >"$work/killed"
    printf '#!/bin/sh\nwhile :; do :; done\n' >"$work/endless"
    printf '#!/bin/sh\necho yes\n' >"$work/grants"
    printf '#!/bin/sh\n' >"$work/silent"
    chmod +x "$work/denies" "$work/killed" "$work/endless" "$work/grants" "$work/silent"
    says 0 segment_ask "$work/grants"
    says 1 segment_ask "$work/silent"
    test "$(cat "$work/told")" = 'invalid Core inputs'
    says 1 eval '(refused segment_ask "$work/silent")'
    test "$(tail -n 1 "$work/told")" = 'a control did not run'
    says 3 segment_ask "$work/denies"
    says 1 segment_ask "$work/killed"
    says 1 segment_ask "$work/missing"
    says 137 limited 1 "$work/endless"
    mkdir "$work/archive" "$work/archive/0"
    : >"$work/errors"
    PATH_CONTROLS=$work/denies
    refused segment_ask "$work/denies"
    refused segment_read 0 "$work/archive" "$work/reply"
    test "$(jq -sc . "$work/errors")" = '["changed","invalid segment 0 out"]'
    for reader in missing killed; do
        PATH_CONTROLS=$work/$reader
        rm -r "$work/reply"
        says 1 segment_read 0 "$work/archive" "$work/reply"
        says 1 eval '(refused segment_ask "$PATH_CONTROLS")'
        test "$(tail -n 1 "$work/told")" = 'a control did not run'
    done
    says 1 segment_read 0 "$work/archive" "$work/none/reply"
    test "$(wc -l <"$work/errors")" -eq 2
)
if [ -n "${UNICORN_SDK:-}" ] && [ -n "${VECTOR_TRIALS:-}" ]; then
    "${CC:-cc}" -std=c11 -D_POSIX_C_SOURCE=200809L -Wall -Wextra -Werror -O2 \
        -I "$UNICORN_SDK/include" "$here/observe.c" "$UNICORN_SDK/lib/libunicorn.a" -lm -lpthread -o host
    "$VECTOR_TRIALS" retail | head -c 50000000 >columns
    "$bin" setup retail | cat - columns | ./host >found 3>accesses 4>after
    cmp states found
    test "$(digest <accesses)" = e711543b020dd1ce3fd85593e11a091574b03feb8d6522a465c727c45b9ee0e3
    "$bin" accesses 32 accesses >last
    test "$(wc -c <last)" -eq $((16+5*24+4096+96+8+192+size))
    # The batch of the retail link fixture loads its constants from the
    # image. Code may be fetched, never read.
    gzip -dc "$here/../retail_link/fixtures/install.gz" >image
    fault() {
        code=0
        ./host <input >found 3>accesses 4>after 2>err || code=$?
        test "$code" = 3
        test ! -s accesses
        test ! -s after
    }
    "$bin" setup image | cat - columns >input
    fault
    test "$(cat err)" = 'out-of-frame Unicorn access in segment 1: read of 8 bytes at 0x1001b8a7c'
    reject 'incomplete retail execution' follow 1 found prefixes
    # Small accesses are counted. Each object ends the run at its limits.
    "$bin" probe 0 | ./host >found 3>accesses 4>after 2>err
    test ! -s err
    test "$(od -An -v -tu8 -j16 -N16 accesses | tr -s ' ')" = ' 4 3'
    test "$(od -An -v -tx1 -j136 -N8 accesses | tr -d ' \n')" = 0000020203010101
    # Program 6 returns to its stop address with the instruction after it.
    for i in 1 2 3 4 5 6; do
        "$bin" probe "$i" >input
        fault
        test "$(wc -c <found)" -eq 784
        cat err
    done >faults
    cat >expected <<'E3'
out-of-frame Unicorn access in segment 0: read of 8 bytes at 0x30ffff001
out-of-frame Unicorn access in segment 0: write of 8 bytes at 0x320000000
out-of-frame Unicorn access in segment 0: write of 8 bytes at 0x330000fa0
out-of-frame Unicorn access in segment 0: read of 8 bytes at 0x100174000
out-of-frame Unicorn access in segment 0: read of 8 bytes at 0x320001fff
out-of-frame Unicorn access in segment 0: read of 8 bytes at 0x320001fff
E3
    cmp expected faults
    echo 'Repeated the emulator run with both programs.'
fi
echo 'segment trial tests passed'
finished=yes
