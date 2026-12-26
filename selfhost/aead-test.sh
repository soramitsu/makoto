#!/bin/sh
# Check the unchanged aead library under its frozen source lock. The pin
# commits to all 54 generated library statements, including the goal order.
set -eu
derive=$1
package=$2
library=$3
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-aead-proof.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
printf 'makoto-seed/1 sha256:e3ddf0a3c77750dd408c5e951a6b94a292c06feb9df95cf10626e8fec1a4932f\n' > "$tmp/lock"
"$package" locked "$library" "$tmp/lock" > "$tmp/input"
"$derive" qualified "$tmp/input" "$here/aead.qualification"

# Each pin below is the independently exported input and statement pair
# for one changed package, so refusal must survive a complete rebind.
refuse() {
    sed "$1" "$tmp/input" > "$tmp/changed"
    printf 'makoto-qualified-statements/1\ninput %s\nstatements %s\ncount 54\n' "$2" "$3" > "$tmp/rebound"
    for pin in "$here/aead.qualification" "$tmp/rebound"; do
        status=0
        "$derive" qualified "$tmp/changed" "$pin" > "$tmp/out" 2> "$tmp/log" || status=$?
        if [ "$status" != 1 ] || [ -s "$tmp/out" ]; then
            echo "Unexpected acceptance or error for $1" >&2
            exit 1
        fi
    done
}

refuse 's/bounded_sum(message_len, geometry.tag_bytes, capacity)/bounded_sum(message_len, geometry.nonce_bytes, capacity)/' \
    c200a7b2fbab65ef5e9433d791cc299e75bccdce4d0580f0689c18ccbd749838 \
    b02f0844f9177f7f023ae6f7459282e9e0d85db630f28cddbd43b6a9bca5d83e
refuse 's/let actual3 = record_len(\&g, 7, 34)/let actual3 = record_len(\&g, 7, 35)/' \
    24bf1c5255367dc05ad00635b9e7e6d134c2a779b73407fa7e2fa667ac342508 \
    7c5506afe4893d0c88286fa41e1abb1e18271f07fc89cfea9b503039298d61de
refuse 's/failed == None \&\& buf == before/failed == None \&\& buf != before/' \
    8c16f85c1097f9c72b768ec52a9ea762ecccb6a29848fafcfcbedfd04c7d002f \
    1295e3cbfc88628de7a6f7f89ec27d5d80ce8e0b4dbb80893bcf38c842927612
refuse 's/Some(23usize)/Some(22usize)/' \
    5dd1a722e16c4e17fe53ee9c3318eb602f659fabc0f839a3e163074dd077ff6b \
    4deee31373149f313c70e2af701d68bb0533f0f9242c4b6aa724f1ed149124de
refuse 's/Some(sealed_len - geometry.tag_bytes)/Some(sealed_len - geometry.nonce_bytes)/' \
    b1b4b221e10ff6db8dd2c125105440fcf50fb4b0d128681162e3d1f18ce1a9c0 \
    535fafec5a1334b6fbbd198873e455a6d918b9c2ff31c09229caefe5dc9a7c5e
echo 'AEAD record lengths, buffer bounds and ten mutation refusals passed.'
