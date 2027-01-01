#!/bin/sh
# Check the full manifest lock, then execute the 17 source modules
# reached from the original data-model client. Other package declarations
# require features outside this module test.
set -eu
regular=${1:?supply the regular compiler}
checked=${2:?supply the checked compiler}
package=${3:?supply the package tool}
libraries=${4:?supply a current or ports libraries directory}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-epoch.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
client="$libraries/iroha_data_model/conformance/epoch"
"$package" lock "$client" > "$tmp/full.lock"
"$package" source "$client" > "$tmp/full.source"
"$package" locked "$client" "$tmp/full.lock" > "$tmp/full.locked"
cmp "$tmp/full.source" "$tmp/full.locked"
set -- iroha_sumeragi/src/sumeragi iroha_data_model/src/epoch_boundary norito/src/payload \
    simdutf8/src/simdutf8 sha3/src/sha3 keccak/src/keccak blake2/src/blake2 sha2/src/sha2 \
    norito/src/sha256 norito/src/frame iroha_sumeragi/src/qc_wire arrayvec/src/arrayvec \
    blst/src/bls_min_pk iroha_crypto/src/bls_pop iroha_crypto/src/iroha_hash \
    iroha_data_model/src/compact_record iroha_version/src/version_wire
{
    for m do printf 'mod %s;\n' "${m##*/}"; done
    cat "$client/src/main.mkt"
    for m do
        printf '\n#file %s\n' "${m##*/}"
        cat "$libraries/$m.mkt"
    done
    for m do
        printf '\n#spec %s\n' "${m##*/}"
        cat "$libraries/$m.spec.mkt"
        if [ -f "$libraries/$m.proof.mkt" ]; then
            printf '\n#proof %s\n' "${m##*/}"
            cat "$libraries/$m.proof.mkt"
        fi
    done
} > "$tmp/modules"
[ "$(grep -c '^#proof ' "$tmp/modules")" -eq 3 ]
[ "$(grep -c '^#\[test\]' "$tmp/modules")" -eq 60 ]
[ "$(grep -c '^example ' "$tmp/modules")" -eq 260 ]
link() {
    set -- -std=c11 -pthread -Werror=return-type "$@"
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/client.c" -o "$tmp/probe"
}
# Use only the supplied fixture bytes. The CLI takes two 32-byte fields
# followed by a little-endian length and the complete serialized result.
for kind in activate retain cancel; do
    f="$client/fixtures/$kind"
    [ "$(wc -c < "$f/trusted.bin")" -eq 64 ]
    [ "$(wc -c < "$f/expected.bin")" -eq 236 ]
    {
        cat "$f/trusted.bin"
        wc -c < "$f/preimage.bin" | LC_ALL=C awk '{
            n=$1; if(n<=1024 || n>65536) exit 2
            for(i=0;i<4;i++){ printf "%c",n%256; n=int(n/256) }
        }'
        cat "$f/preimage.bin"
    } > "$tmp/$kind.packet"
    LC_ALL=C od -An -v -tu1 "$f/expected.bin" | awk '{for(i=1;i<=NF;i++)print $i}' > "$tmp/$kind.expected"
done
dd if="$tmp/activate.packet" of="$tmp/truncated" bs=1 count=91 2>/dev/null
cat "$client/fixtures/activate/trusted.bin" > "$tmp/empty"
printf '\000\000\000\000' >> "$tmp/empty"
cat "$client/fixtures/activate/trusted.bin" > "$tmp/oversize"
printf '\001\000\001\000' >> "$tmp/oversize"
refuse() {
    rc=0
    "$tmp/probe" < "$tmp/$1" > "$tmp/out" || rc=$?
    [ "$rc" = "$2" ] && [ ! -s "$tmp/out" ] || exit 1
}
for tool in "$regular" "$checked"; do
    "$tool" < "$tmp/modules" > "$tmp/client.c"
    [ "$(grep -c '^f_[0-9][0-9]*_.*();$' "$tmp/client.c")" -eq 60 ]
    if [ "$tool" = "$checked" ]; then
        [ "$(grep -c '^m_bool admitted=1;' "$tmp/client.c")" -eq 260 ]
    fi
    link -DMAKOTO_TEST -O2
    "$tmp/probe"
    link -O2
    for kind in activate retain cancel; do
        "$tmp/probe" < "$tmp/$kind.packet" > "$tmp/out"
        awk '{for(i=1;i<=NF;i++)print $i}' "$tmp/out" > "$tmp/actual"
        cmp "$tmp/$kind.expected" "$tmp/actual"
    done
    refuse empty 1
    refuse truncated 2
    refuse oversize 2
done
echo "Epoch boundaries passed 17 original modules, 60 tests, 260 checked proposals, three captures and three refusals."

