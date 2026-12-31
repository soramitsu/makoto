#!/bin/sh
# Lock an explicit Makoto 0.2 port in a new directory. The external
# dependency and the compatibility fixture retain their own identities.
set -eu
export LC_ALL=C
if [ "$#" != 2 ]; then
    echo "usage: $0 LIBRARIES NEW_DIRECTORY" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
lib=$(CDPATH='' cd "$1" && pwd -P)
bin=${BIN:-target/toolchain}
pkg=$bin/makoto-package
parent=$(CDPATH='' cd "$(dirname "$2")" && pwd -P)
out=$parent/$(basename "$2")
case "$out/" in "$lib/"*|"$here/"*) exit 2 ;; esac
mkdir "$out"

copy_source() {
    for part in "$1" "$1/Kamotsu.toml" "$1/src"; do
        test ! -L "$part"
    done
    mkdir "$2"
    cp "$1/Kamotsu.toml" "$2/"
    cp -R "$1/src" "$2/"
}

for name in url language_tags serde_urlencoded; do
    copy_source "$lib/$name" "$out/$name"
    tree=$(awk -v name="$name" '$1=="local" && $2==name { print $3 }' "$here/library-locks.tsv")
    "$pkg" verify-tree "$out/$name" "$tree" > /dev/null
done
app=$out/serde_urlencoded
copy_source "$lib/serde_urlencoded/conformance" "$app/conformance"
copy_source "$here/locale" "$out/locale"
"$pkg" verify-tree "$out/locale" e8118614b125835540ac552b767df9e4aecf34ac692922caafee8540abf8cd36 > /dev/null

# Use the caller's verification settings and the local locale path.
sed -e 's/name = "serde_urlencoded"/name = "niue_locale"/' -e '/^\[dependencies\]/,$d' "$app/Kamotsu.toml" > "$out/locale/Kamotsu.toml"
printf '[library]\nmodules = ["locale"]\n' >> "$out/locale/Kamotsu.toml"
for item in "$app" "$app/conformance"; do
    sed 's|\.\./\.\./\.\./niue-payments/niue-makoto/locale|../locale|' "$item/Kamotsu.toml" > "$out/manifest"
    if cmp -s "$out/manifest" "$item/Kamotsu.toml"; then exit 1; fi
    mv "$out/manifest" "$item/Kamotsu.toml"
done

# Never derive an expected identity from the source being checked.
lock() {
    printf 'makoto-seed/1 sha256:%s\n' "$3" > "$out/$1.pin"
    "$pkg" locked "$2" "$out/$1.pin" > "$out/$1.input"
    "$pkg" source "$2" > "$out/source"
    cmp "$out/$1.input" "$out/source"
}
lock locale "$out/locale" dd6eac36eaa80700910305b601447d6afde7a93a7eaf1932652394f94d5a3c41
lock serde_urlencoded "$app" 924f713ce83391142f18e698cfd0061cedc5c4ccb8e3662c8d12a074e6d86dfe
lock conformance "$app/conformance" 6f4cec9b629465ef702e24117faf55d666c3e0c0098abaf186427521aab03c86

# Language negotiation, selected locale, unsupported and malformed input.
{
    printf '\005\000\000\005\000\000\000ja'
    printf '\005\000\000\006\000\000\000niu'
    printf '\005\000\000\007\001\000\002enja'
    printf '\005\000\000\006\001\000\001xja'
    printf '\005\000\000\000'
} > "$out/requests"
printf 'L 2 2 3\nL 1 1 2\nL 2 0 3\nL 2 2 3\nL ?\n' > "$out/answers"
for mode in seed checked; do
    for name in locale serde_urlencoded conformance; do
        tool=$out/$name-$mode
        "$bin/makoto-$mode" < "$out/$name.input" > "$tool.c"
        set -- -std=c11 -pthread -O1 -Werror=return-type -Werror=incompatible-pointer-types
        if [ "${SANITIZE:-0}" = 1 ]; then
            set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
        fi
        if [ "$name" = conformance ]; then
            "${CC:-cc}" "$@" "$tool.c" -o "$tool"
            "$tool" < "$out/requests" > "$out/$mode.answers"
            cmp "$out/answers" "$out/$mode.answers"
        else
            "${CC:-cc}" "$@" -DMAKOTO_TEST "$tool.c" -o "$tool"
            "$tool"
        fi
    done
done
echo 'Three alternative source locks and five language cases passed in both modes.'
