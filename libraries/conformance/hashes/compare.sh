#!/bin/sh
# Compare the hash and permutation drivers with frozen independent records.
#   sh compare.sh [LIBRARIES]
# LIBRARIES holds the sha2, sha3, blake2 and keccak packages. The default is
# this checkout's libraries directory. BIN selects the Makoto tools.
# SANITIZE=1 adds AddressSanitizer and UndefinedBehaviorSanitizer.
set -eu
export LC_ALL=C
if [ "$#" -gt 1 ]; then
    echo "usage: $0 [LIBRARIES]" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
repo=$(CDPATH='' cd "$here/../../.." && pwd -P)
libraries=$(CDPATH='' cd "${1:-$repo/libraries}" && pwd -P)
bin=${BIN:-"$repo/target/toolchain"}
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-hashes.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
digest() {
    if command -v sha256sum >/dev/null 2>&1; then sha256sum; else shasum -a 256; fi | cut -d ' ' -f 1
}
# The output of the original independent executable.
if [ "$(digest < "$here/reference.txt")" != 0fecc9374a461da88734055fba33c895d07ab7be0d4ba0fdf8671b0ab10a8c44 ]; then
    echo "The reference records differ from the pinned output." >&2
    exit 1
fi
for name in sha2 sha3 blake2 keccak; do
    mkdir "$work/$name"
    cp -R "$libraries/$name/Kamotsu.toml" "$libraries/$name/src" "$work/$name/"
done
set -- -std=c11 -O2 -Werror=return-type
if [ "${SANITIZE:-0}" = 1 ]; then
    set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
fi
cc=${CC:-cc}

# The package under test, its record names in the reference and their number.
while read -r name records count; do
    package=$work/vectors_$name
    mkdir -p "$package/src"
    {
        printf '[package]\nname = "vectors_%s"\nversion = "0.1.0"\nedition = "2027"\n' "$name"
        printf '[toolchain]\nmakoto = "0.2.0"\n[capabilities]\nio = true\n'
        printf '[dependencies]\n%s = { path = "../%s" }\n' "$name" "$name"
    } > "$package/Kamotsu.toml"
    cp "$repo/toolchain/maintainer/hashes/$name.mkt" "$package/src/main.mkt"
    [ "$name" != sha3 ] || cp "$here/sponge.mkt" "$package/src/"
    helper=bytes
    [ "$name" != keccak ] || helper=permutation
    cp "$here/$helper.mkt" "$package/src/output.mkt"
    # Each driver ends every number with a space.
    grep -E "^($records) " "$here/reference.txt" > "$work/records"
    sed -e 's/^[^ ]* [^ ]* //' -e 's/$/ /' "$work/records" > "$work/expected"
    if [ "$(wc -l < "$work/expected")" -ne "$count" ]; then
        echo "Expected $count reference records for $name." >&2
        exit 1
    fi
    for build in build build-checked; do
        "$bin/makoto-package" "$build" "$package" > "$work/driver.c"
        "$cc" "$@" "$work/driver.c" -o "$work/driver"
        "$work/driver" < /dev/null > "$work/results"
        if ! cmp "$work/expected" "$work/results" >&2; then
            different=$(awk 'NR == FNR { want[FNR] = $0; next } want[FNR] != $0 { print FNR; exit }' \
                "$work/expected" "$work/results")
            echo "$name $build differs at $(sed -n "${different:-1}p" "$work/records" | cut -d ' ' -f 1,2)." >&2
            exit 1
        fi
        echo "$name $build matched $count independent records"
    done
done <<'TABLE'
sha2 Sha224|Sha256|Sha384|Sha512|Sha512_224|Sha512_256 30
sha3 Sha3_224|Sha3_256|Sha3_384|Sha3_512|Keccak256|Shake128|Shake256 21
blake2 Blake2b 12
keccak p1600 25
TABLE
