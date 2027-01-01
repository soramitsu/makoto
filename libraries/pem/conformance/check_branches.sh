#!/bin/sh
# List the conditional branches in the machine code of pem's private-key path.
#   sh check_branches.sh [LIBRARIES]
# LIBRARIES holds the pinned zeroize. The default is this checkout's libraries
# directory. b64_value must have none, and b64_char only the check of its contract
# (a sextet is at most 63), which every key passes. NOTES.md ("Secret handling")
# says what the branches of the other functions may depend on; read the list after
# a change to them. BIN selects the Makoto tools and CC the C compiler, which must
# be clang on macOS. TARGETS replaces the two targets.
set -eu
export LC_ALL=C
if [ "$#" -gt 1 ]; then
    echo "usage: $0 [LIBRARIES]" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
libraries=$(CDPATH='' cd "${1:-$here/../..}" && pwd -P)
bin=${BIN:-"$here/../../../target/toolchain"}
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-pem-branches.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
mkdir -p "$work/tree/pem/conformance" "$work/tree/zeroize"
cp -R "$here/../Kamotsu.toml" "$here/../src" "$work/tree/pem/"
cp -R "$here/Kamotsu.toml" "$here/src" "$work/tree/pem/conformance/"
cp -R "$libraries/zeroize/Kamotsu.toml" "$libraries/zeroize/src" "$work/tree/zeroize/"
"$bin/makoto-package" build "$work/tree/pem/conformance" > "$work/driver.c"
# The flags of a release build.
set -- -std=c11 -O3 -fwrapv -fno-strict-aliasing -fno-builtin -fno-stack-protector \
    -fno-stack-check -D_FORTIFY_SOURCE=0 -g0 -w
# Keep the named functions out of line. Their callees are still inlined.
apart() {
    cp "$work/driver.c" "$work/$1.c"
    file=$1
    shift
    for name in "$@"; do
        # A declaration is one type and the function. A call has more in front.
        declaration="^[a-z][a-z0-9_]* f_[0-9]*_$name(.*);\$"
        if [ "$(grep -c "$declaration" "$work/$file.c")" -ne 1 ]; then
            echo "The C code has no single function $name." >&2
            exit 1
        fi
        sed "s/$declaration/__attribute__((noinline)) &/" "$work/$file.c" > "$work/edited"
        mv "$work/edited" "$work/$file.c"
    done
}
# Print the conditional branches of a function and their number.
branches() {
    awk -v name="$2" '
        /^_?f_[0-9]+_[a-z0-9_]+:/ {
            label = $1; sub(/^_?f_[0-9]+_/, "", label); sub(/:.*/, "", label)
            inside = label == name; if (inside) { found = 1; lines = 0; count = 0 }
        }
        inside { lines++ }
        inside && $1 != "jmp" && $1 ~ /^(b\.[a-z]+|cbn?z|tbn?z|j[a-z]+)$/ { count++; print "    " $0 }
        inside && /\.cfi_endproc/ { print "  " name ": " lines " lines, " count " conditional branches"; inside = 0 }
        END { exit !found }' "$1"
}
# b64_char may only compare its argument with 63 or 64, once.
range_check() {
    awk '
        /^_?f_[0-9]+_b64_char:/ { inside = 1; found = 1 }
        inside && $1 ~ /^(cmp|subs|test|tst)/ { compared = $0 }
        inside && $1 != "jmp" && $1 ~ /^(b\.[a-z]+|cbn?z|tbn?z|j[a-z]+)$/ {
            count++
            if ($1 ~ /^[ct]bn?z/ || compared !~ /^[ \t]*cmp[a-z]*[ \t].*[#$]6[34]([^0-9]|$)/) other = 1
        }
        inside && /\.cfi_endproc/ { inside = 0 }
        END { exit !(found && count <= 1 && !other) }' "$1"
}
apart small b64_value b64_char scalar_in_range zero_prefix copy_into copy
apart whole body write_body ec_output
for target in ${TARGETS:-arm64-apple-macos14.0 x86_64-apple-macos14.0}; do
    for file in small whole; do
        "${CC:-cc}" "$@" -target "$target" -S -o "$work/$file.s" "$work/$file.c"
    done
    echo "== $target"
    branches "$work/small.s" b64_value > "$work/found"
    cat "$work/found"
    if ! grep -q ", 0 conditional branches$" "$work/found"; then
        echo "b64_value has a conditional branch." >&2
        exit 1
    fi
    branches "$work/small.s" b64_char
    if ! range_check "$work/small.s"; then
        echo "b64_char has a branch other than the check of its contract." >&2
        exit 1
    fi
    for name in scalar_in_range zero_prefix copy_into copy; do
        branches "$work/small.s" "$name" > "$work/found"
        cat "$work/found"
        # Each has a loop. A count of 0 would mean that the search is broken.
        if grep -q ", 0 conditional branches$" "$work/found"; then
            echo "No branch was found in $name." >&2
            exit 1
        fi
    done
    for name in body write_body ec_output; do branches "$work/whole.s" "$name"; done
done
