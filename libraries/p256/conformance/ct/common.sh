# Shared by check.sh and residue.sh, which set `here` to this directory.
# BIN selects the Makoto tools, SANITIZE=1 adds the C sanitizers to the
# checker, and WORK names a new directory that keeps the work files.
bin=${BIN:-"$here/../../../../target/toolchain"}
if [ -n "${WORK:-}" ]; then
    work=$WORK
    mkdir "$work"
else
    work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-p256.XXXXXXXX")
    trap 'rm -rf "$work"' EXIT
fi
trap 'exit 1' HUP INT TERM

digest() { openssl dgst -sha256 -r "$1" | cut -d ' ' -f 1; }
# The pinned digest of a name in archive.tsv.
pinned() { awk -F '\t' -v name="$1" '$1 == name { print $2 }' "$here/archive.tsv"; }
unpack() { # NAME FILE
    gzip -dc "$here/archive/$1.gz" > "$2"
    if [ "$(digest "$2")" != "$(pinned "$1")" ]; then
        echo "The archived $1 does not have the pinned digest." >&2
        exit 1
    fi
}
# Write release.c and core.txt of an archived shape.
archived() { # SHAPE
    if [ "$(digest "$here/../../src/p256.mkt")" != "$(pinned p256.mkt)" ]; then
        echo "src/p256.mkt has changed since its C was archived, so this check says nothing about it." >&2
        exit 1
    fi
    unpack "$1.c" "$work/release.c"
    unpack "${1%-checked}.core" "$work/core.txt"
}
# Build the checker as p256_ct.
build_checker() {
    "$bin/makoto-package" build "$here" > "$work/p256_ct.c"
    set -- -std=c11 -O1 -Werror=return-type
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    cc "$@" "$work/p256_ct.c" -o "$work/p256_ct"
}
# The compiler and arguments of a release build of a Makoto program.
target=arm64-apple-macos14.0
sdk=$(xcrun --show-sdk-path)
resources=$(clang -print-resource-dir)
compile() { # ARGUMENT...
    clang --no-default-config -target "$target" -std=c11 -O3 -fwrapv -fno-strict-aliasing -Wall -Wextra \
        -Wdate-time -Wno-infinite-recursion -fno-stack-check -fno-stack-protector -fno-builtin -fno-modules \
        -fno-autolink -D_FORTIFY_SOURCE=0 -g0 -integrated-as -isysroot "$sdk" -nostdinc \
        -isystem "$resources/include" -isystem "$sdk/usr/include" -fstack-check "$@"
}
