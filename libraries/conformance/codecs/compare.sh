#!/bin/sh
# Compare the codec consumer with the independent Makoto reference.
#   sh compare.sh [LIBRARIES]
# LIBRARIES holds the hex, base64 and adler2 packages. The default is this
# checkout's libraries directory. BIN selects the Makoto tools. SANITIZE=1
# adds AddressSanitizer and UndefinedBehaviorSanitizer.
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
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-codecs.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

driver=$work/conformance/codecs
mkdir -p "$driver"
cp -R "$here/Kamotsu.toml" "$here/src" "$driver/"
for name in hex base64 adler2; do
    mkdir "$work/$name"
    cp -R "$libraries/$name/Kamotsu.toml" "$libraries/$name/src" "$work/$name/"
done
compile() {
    source=$1
    output=$2
    shift 2
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" -std=c11 -O2 -Werror=return-type "$@" "$source" -o "$output"
}
digest() {
    if command -v sha256sum >/dev/null 2>&1; then sha256sum; else shasum -a 256; fi | cut -d ' ' -f 1
}

"$bin/makoto-seed" < "$repo/toolchain/maintainer/codecs.mkt" > "$work/reference.c"
compile "$work/reference.c" "$work/reference"
"$work/reference" < /dev/null > "$work/expected"
# The output of the original Rust reference, including every space.
if [ "$(digest < "$work/expected")" != ad94b7fd4de5051d5ca64df96320d31c2856a004708ede9cb19d9235e87ed8a6 ]; then
    echo "The reference differs from the six pinned records." >&2
    exit 1
fi
"$bin/makoto-package" source "$driver" > "$work/source.mkt"
tests=$(grep -c '^#\[test\]' "$work/source.mkt" || :)
if [ "$tests" -lt 8 ]; then
    echo "Expected at least 8 codec tests, found $tests." >&2
    exit 1
fi
for build in build build-checked; do
    "$bin/makoto-package" "$build" "$driver" > "$work/$build.c"
    compile "$work/$build.c" "$work/$build-tests" -DMAKOTO_TEST
    "$work/$build-tests" < /dev/null
    compile "$work/$build.c" "$work/$build"
    "$work/$build" < /dev/null > "$work/$build.out"
    index=0
    for record in 'lower hex' 'upper hex' 'standard base64' 'URL base64' 'acceptance masks' 'Adler-32'; do
        index=$((index + 1))
        sed -n "${index}p" "$work/expected" > "$work/one"
        if ! sed -n "${index}p" "$work/$build.out" | cmp -s - "$work/one"; then
            echo "$build disagrees with the reference for $record." >&2
            exit 1
        fi
    done
    cmp "$work/expected" "$work/$build.out"
    echo "$build passed $tests tests and matched all $index reference records"
done
