#!/bin/sh
# Check that aes_gcm's secret wipes survive the C compiler.
#   sh wipes.sh [LIBRARIES]
# LIBRARIES holds aes, ctr, ghash, polyval, subtle and zeroize. The default is
# this checkout's libraries directory. BIN selects the Makoto tools and CC the
# C compiler, which must be clang on macOS. TARGETS replaces the two targets.
#
# The program under test is ../bench. The first part compares its assembly
# with that of a copy without the wipe16 calls. The second part calls
# seal_into and open_into once and searches the dead stack for secrets.
set -eu
export LC_ALL=C
if [ "$#" -gt 1 ]; then
    echo "usage: $0 [LIBRARIES]" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
libraries=$(CDPATH='' cd "${1:-$here/../..}" && pwd -P)
bin=${BIN:-"$here/../../../target/toolchain"}
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-aes-wipes.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cc=${CC:-cc}
"$bin/makoto-package" build "$here/reference" > "$work/reference.c"
"$cc" -std=c11 -O2 -Werror=return-type "$work/reference.c" -o "$work/reference"
mkdir -p "$work/tree/aes_gcm/bench"
cp -R "$here/../Kamotsu.toml" "$here/../src" "$work/tree/aes_gcm/"
cp -R "$here/../bench/Kamotsu.toml" "$here/../bench/src" "$work/tree/aes_gcm/bench/"
for name in aes ctr ghash polyval subtle zeroize; do
    mkdir "$work/tree/$name"
    cp -R "$libraries/$name/Kamotsu.toml" "$libraries/$name/src" "$work/tree/$name/"
done
cd "$work"
"$bin/makoto-package" build tree/aes_gcm/bench > program.c
# The flags of a release build.
set -- -std=c11 -O3 -fwrapv -fno-strict-aliasing -fno-builtin -fno-stack-protector \
    -fno-stack-check -D_FORTIFY_SOURCE=0 -g0 -w

./reference sites program.c > sites
diff - sites >&2 <<'END'
apply_keystream wipes block after encrypt_block
tag_into wipes digest after encrypt_block
tag_into wipes mask after encrypt_block
seal_core wipes h after tag_into
seal_core wipes mac after tag_into
open_core wipes h after tag_into
open_core wipes expected after tag_matches
END
echo "The C has all 7 wipes in place."
./reference isolate program.c > isolated.c
./reference unwiped isolated.c > isolated-unwiped.c
./reference unwiped program.c > unwiped.c
for target in ${TARGETS:-arm64-apple-macos14.0 x86_64-apple-macos14.0}; do
    for name in isolated isolated-unwiped program unwiped; do
        "$cc" "$@" -target "$target" -S -o "$name.s" "$name.c"
    done
    echo "== $target"
    ./reference machine isolated.s isolated-unwiped.s program.s unwiped.s
    # Without the wipes the same count must fail.
    if ./reference machine isolated-unwiped.s isolated-unwiped.s unwiped.s unwiped.s > /dev/null 2>&1; then
        echo "The count accepted a program without wipes." >&2
        exit 1
    fi
done
dead() {
    program=$1
    call=$2
    shift 2
    name=seal_into
    [ "$call" = seal ] || name=open_into
    name=$(sed -n "s/^m_outcome \\(f_[0-9]*_$name\\)(.*/\\1/p" "$program.c" | sort -u)
    {
        echo "#define main original_main"
        cat "$program.c"
        echo "#undef main"
        ./reference harness "$call" "$name"
    } > harness.c
    "$cc" "$@" -o harness harness.c
    ./harness > output
    ./reference scan "$call" output
}
for call in seal open refused; do
    echo "== dead stack after $call"
    dead program "$call" "$@"
done
# The scan must find what a program without wipes leaves behind.
for call in seal refused; do
    if dead unwiped "$call" "$@" > found 2>&1; then
        echo "The scan accepted a program without wipes." >&2
        exit 1
    fi
    grep -E '^  FOUND  (H = |expected tag)' found > /dev/null
done
echo "Both checks refused the program without wipes."
