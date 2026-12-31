#!/bin/sh
# Each archive version has its own renderer, base and exact set of
# eligible selectors. Include identical source under two versions,
# linked source trees, and the definition-free archives.
set -eu
derive=${1:?expected makoto-derive}
driver=${2:?expected makoto-package}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pins=$here/source-pinned
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-versioned-selections.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C
reject() {
    code=0
    "$@" > "$work/out" 2> "$work/err" || code=$?
    if [ "$code" != 1 ] || [ -s "$work/out" ]; then
        echo "Expected refusal with no output from $*" >&2
        cat "$work/err" >&2
        exit 1
    fi
}

total=0
exercise() {
    version=$1
    pkg=$pins/$2
    pin=$pins/$3.pin
    wire=$work/$3.wire
    count=$4
    shift 4
    issue=issue-selections-v$version
    check=source-selections-v$version
    "$derive" "$issue" "$pkg" "$pin" > "$wire"
    [ "$(wc -l < "$wire")" -eq "$count" ]
    [ "$(grep -Fc "\"profile\":\"makoto-source-selection/$version\"," "$wire")" -eq "$count" ]
    for expected do
        methods=${expected%:*}
        number=${expected#*:}
        observed=$(grep -Ec "\"method\":($methods)\}$" "$wire" || true)
        if [ "$observed" != "$number" ]; then
            echo "Unexpected count of selector $methods in $wire (expected $number, observed $observed)" >&2
            exit 1
        fi
    done
    "$derive" "$check" "$pkg" "$pin" "$wire"
    total=$((total + count))
    sed '1s/"method":[0-9]*/"method":0/' "$wire" > "$work/changed"
    reject "$derive" "$check" "$pkg" "$pin" "$work/changed" --build
    reject "$derive" source-selections-v1 "$pkg" "$pin" "$wire"
    if [ "$full" = full ]; then
        "$driver" lock "$pkg" > "$work/lock"
        for mode in build build-checked; do
            "$derive" "$check" "$pkg" "$pin" "$wire" "--$mode" > "$work/verified.c"
            "$driver" "$mode-locked" "$pkg" "$work/lock" > "$work/plain.c"
            cmp "$work/verified.c" "$work/plain.c"
            "${CC:-cc}" -std=c11 -Werror=return-type -DMAKOTO_TEST "$work/verified.c" -o "$work/suite"
            "$work/suite"
        done
    fi
}
full=${3:-}
exercise 2 adler2 adler2 69 154:1
exercise 2 ctr-current ctr-current 71 154:4
exercise 3 sha2-current sha2-current 700 155:4
exercise 4 ed25519 ed25519-current 97 '257|258|259:7' 158:2
exercise 5 subtle subtle 66 159:4 160:8
exercise 6 hmac-closure/hmac hmac 804 161:14 162:3
exercise 7 base64 base64 378 163:24 164:26 165:23 166:4
exercise 8 byteorder byteorder 184 167:18 168:16 169:11 170:8
exercise 9 keccak keccak 210 171:6 172:7 173:2
exercise 10 sha3 sha3 435 174:4 175:21 176:7 177:6 178:9 179:2 180:4 181:1
exercise 11 arrayvec arrayvec 96 182:8 283:3
exercise 11 adler2 adler2-v11 69 182:0 283:0
exercise 12 bytes bytes 441 184:6 185:7 186:5 187:30
[ "$total" = 3620 ]

# Old and new versions pin identical Adler source and statements.
# Exercise the profile and base independently, then cross both pins.
reject "$derive" issue-selections-v11 "$pins/adler2" "$pins/adler2.pin"
reject "$derive" issue-selections-v2 "$pins/adler2" "$pins/adler2-v11.pin"
reject "$derive" source-selections-v11 "$pins/adler2" "$pins/adler2-v11.pin" "$work/adler2.wire"
reject "$derive" source-selections-v2 "$pins/adler2" "$pins/adler2.pin" "$work/adler2-v11.wire"
sed 's|selection/2|selection/11|' "$work/adler2.wire" > "$work/wrong-base"
reject "$derive" source-selections-v11 "$pins/adler2" "$pins/adler2-v11.pin" "$work/wrong-base"
sed 's|selection/11|selection/2|' "$work/adler2-v11.wire" > "$work/wrong-profile"
reject "$derive" source-selections-v11 "$pins/adler2" "$pins/adler2-v11.pin" "$work/wrong-profile"
sed 's/"method":283}/"method":183}/' "$work/arrayvec.wire" > "$work/changed"
reject "$derive" source-selections-v11 "$pins/arrayvec" "$pins/arrayvec.pin" "$work/changed"
sed '1s/"method":[0-9]*/"method":283/' "$work/adler2.wire" > "$work/changed"
reject "$derive" source-selections-v2 "$pins/adler2" "$pins/adler2.pin" "$work/changed"

# Versions 10 and 11 render the same arrayvec inventory, but only
# version 11 supplies the eleven storage checks. Keep all 96 original
# goals and change both the base and profile on every record.
sed 's@archive/11 archive-coverage-v162@archive/10 archive-coverage-v161@' "$pins/arrayvec.pin" > "$work/old.pin"
rc=0
"$derive" source-archive-v10 "$pins/arrayvec" "$work/old.pin" > "$work/old.coverage" || rc=$?
[ "$rc" = 3 ]
grep -q '^total 96 .* open 11$' "$work/old.coverage"
sed '
s/"base":"sha256:[0-9a-f]*"/"base":"sha256:a2f1eaaa0c4e8b74735721637c1ba0d79bb08b0698c5d29d7461c541ccfbef39"/
s|selection/11|selection/10|
' "$work/arrayvec.wire" > "$work/old.wire"
reject "$derive" issue-selections-v10 "$pins/arrayvec" "$work/old.pin"
reject "$derive" source-selections-v10 "$pins/arrayvec" "$work/old.pin" "$work/old.wire"

# Both the root and the dependency are bound. Pinning the edited
# assert separately must reach the proof check and still fail.
cp -R "$pins/hmac-closure" "$work/edit"
printf '\n' >> "$work/edit/sha2/src/sha2.spec.mkt"
reject "$derive" source-selections-v6 "$work/edit/hmac" "$pins/hmac.pin" "$work/hmac.wire"
cp "$pins/hmac-closure/sha2/src/sha2.spec.mkt" "$work/edit/sha2/src/"
sed -e 's/assert accepted;/assert !accepted;/' \
    -e 's/assert accepted && !refused && !truncated;/assert accepted \&\& refused \&\& !truncated;/' \
    "$pins/hmac-closure/hmac/src/hmac.mkt" > "$work/edit/hmac/src/hmac.mkt"
rc=0
"$derive" source-archive-v6 "$work/edit/hmac" "$pins/hmac-false.pin" > "$work/false.coverage" || rc=$?
[ "$rc" = 3 ]
grep -Fxq 'open hmac::one_shot_tag_verifies_against_stream#s9.assert.1' "$work/false.coverage"
grep -Fxq 'open hmac::verify_refuses_altered_and_short_tags#s20.assert.1' "$work/false.coverage"
reject "$derive" issue-selections-v6 "$work/edit/hmac" "$pins/hmac-false.pin"
# Rebind every base and both changed goals. The corresponding linked
# checks must refuse the false assertions even with well-formed records.
sed '
s/"base":"sha256:[0-9a-f]*"/"base":"sha256:298b006479df87e06b4399121452cd979db180c109e3b8b987073b2439df68dc"/
723s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:928e30945e5eaaa8271d1af3ccfec93fdad621f86165bff3b1ca995cd03dfb19"/
726s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:99bac90387f0718f565fe816c3b4c40b0e426716acea52d00c8719d2c3a2e02c"/
' "$work/hmac.wire" > "$work/rebound"
reject "$derive" source-selections-v6 "$work/edit/hmac" "$pins/hmac-false.pin" "$work/rebound"
echo 'Replayed 3,620 source checks across 13 pins and 11 archive versions and rejected the crossed or altered records.'
