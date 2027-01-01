#!/bin/sh
# Compare the norito_json library with the reference in this directory.
#   sh compare.sh
# BIN selects the Makoto tools. SANITIZE=1 adds AddressSanitizer and
# UndefinedBehaviorSanitizer. That can take hours. LONGEST=N gives the
# unchanged library only the texts of at most N bytes, by default 1000.
set -eu
export LC_ALL=C
if [ "$#" -ne 0 ]; then
    echo "usage: $0" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
libraries=$(CDPATH='' cd "$here/../.." && pwd -P)
bin=${BIN:-"$libraries/../target/toolchain"}
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-norito-json.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
longest=${LONGEST:-1000}
case $longest in
    0* | *[!0-9]*)
        echo "LONGEST must be a number of bytes." >&2
        exit 2
        ;;
esac
set -- -std=c11 -O2 -Werror=return-type
if [ "${SANITIZE:-0}" = 1 ]; then
    set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
fi
digest() {
    if command -v sha256sum >/dev/null 2>&1; then sha256sum; else shasum -a 256; fi | cut -d ' ' -f 1
}
same() {
    if [ "$(digest < "$1")" != "$2" ]; then
        echo "The $3 differ from the pinned digest." >&2
        exit 1
    fi
}
# The driver links serde_urlencoded for its Debug text. That package's
# language module needs niue_locale from another repository. The driver does
# not use the module, so the copy leaves it out.
tree=$work/tree
mkdir -p "$tree/norito_json/conformance" "$tree/url" "$tree/serde_urlencoded"
cp -R "$here/../Kamotsu.toml" "$here/../src" "$here/../message" "$tree/norito_json/"
cp -R "$here/driver" "$tree/norito_json/conformance/"
for name in url serde_urlencoded; do
    cp -R "$libraries/$name/Kamotsu.toml" "$libraries/$name/src" "$tree/$name/"
done
rm "$tree"/serde_urlencoded/src/ue_language.*
sed -e '/^niue_locale = /d' -e '/^language_tags = /d' -e 's/"ue_language", //' \
    "$libraries/serde_urlencoded/Kamotsu.toml" > "$tree/serde_urlencoded/Kamotsu.toml"
build_c() {
    "$bin/makoto-package" "$1" "$2" > "$work/program.c"
    shift 2
    "${CC:-cc}" "$@" "$work/program.c" -o "$work/program"
}
build_c build "$here/reference" "$@"
mv "$work/program" "$work/reference"
"$work/reference" records 1048576 > "$work/records"
"$work/reference" lines 1048576 > "$work/expected"
same "$work/records" 5f7d2d12f18d394caa8d83ef8a670b81483d9b5ca3b42dc94571c0d30d93b8cb records
same "$work/expected" c59a85d249f31e430f2b1c93b7844841c3178ce351acb7b98aeb7f3527284582 "expected lines"
# The verdicts that CPython's float() gave on the same numbers.
"$work/reference" floats > "$work/floats"
same "$work/floats" ea22265a13d05f2541d382797e3416fb431406ea18939c12fc5aef47699778ee "verdicts on floats"
# The contracts read a text again at every byte and nest one call for each,
# up to 1024. The unchanged library therefore gets only the shorter texts, in
# both builds. Eight programs share them.
parts=8
check() {
    "$work/reference" records "$longest" "$1" "$parts" > "$work/records.$1"
    "$work/reference" lines "$longest" "$1" "$parts" > "$work/expected.$1"
    "$work/program" < "$work/records.$1" > "$work/lines.$1"
    cmp "$work/expected.$1" "$work/lines.$1"
    echo done > "$work/done.$1"
}
for build in build build-checked; do
    build_c "$build" "$tree/norito_json/conformance/driver" "$@"
    part=0
    while [ "$part" -lt "$parts" ]; do
        check "$part" &
        part=$((part + 1))
    done
    wait
    matched=0
    part=0
    while [ "$part" -lt "$parts" ]; do
        if [ ! -f "$work/done.$part" ]; then
            echo "$build failed in part $part of $parts." >&2
            exit 1
        fi
        rm "$work/done.$part"
        matched=$((matched + $(wc -l < "$work/lines.$part")))
        part=$((part + 1))
    done
    echo "$build matched $matched texts of at most $longest bytes"
done
# All texts, with a copy of the library without its contracts. Only clauses,
# assertions, ghost bindings and proof blocks go. A clause ends before the next
# clause, the body or a line with a semicolon, which stays. A proof block ends
# at the brace below its first letter. Lemmas stay whole. They don't run.
find "$tree" -name '*.mkt' ! -name '*.proof.mkt' > "$work/sources"
while read -r file; do
    awk '
        /^(pub )?lemma /, /^}$/ { print; next }
        /^ *proof \{$/ { block = $0; sub(/proof \{/, "}", block) }
        block != "" { if ($0 == block) block = ""; next }
        /^ *(requires|ensures|invariant) / { skip = 1 }
        /^ *(decreases|uses) / || /^ *\{$/ { skip = 0 }
        skip { if (/;$/) { print ";"; skip = 0 } next }
        /^ *(assert|ghost let) .*;$/ { next }
        { print }' "$file" > "$work/plain"
    cp "$work/plain" "$file"
done < "$work/sources"
build_c build "$tree/norito_json/conformance/driver" "$@"
"$work/program" < "$work/records" > "$work/lines"
"$work/reference" report < "$work/lines" > "$work/found" || {
    cat "$work/found" >&2
    exit 1
}
diff "$here/cases/expected.txt" "$work/found" >&2
cat "$work/found"
