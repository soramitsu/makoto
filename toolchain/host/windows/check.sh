#!/bin/sh
# Test what the programs for Windows add to the generated C.
#   check.sh [COMPILER]   (default target/toolchain/makoto-seed)
# On Windows, in the shell of Git, this builds host_windows_test.mkt with the
# compiler in WINDOWS_CC (see cc) and runs it. On macOS it runs against
# stand_in.c, which shows how the code uses the Windows API and not how
# Windows behaves. Elsewhere only the division is run. With WINDOWS_CC on
# another system the programs are also compiled and linked for Windows.
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd -P)
compiler=${1:-$root/target/toolchain/makoto-seed}
case $compiler in /*|[A-Za-z]:*) ;; *) compiler=$PWD/$compiler ;; esac
cd "$root"
here=toolchain/host/windows
tmp=$(mktemp -d "${TMPDIR:-/tmp}/host-windows.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
case $(uname -s) in
    MINGW*|MSYS*|CYGWIN*) system=windows ;;
    Darwin)
        system=macos
        # The stand-in refuses links in directory walks, including /var.
        tmp=$(CDPATH='' cd "$tmp" && pwd -P)
        ;;
    *) system=other ;;
esac

# The division that programs for Visual Studio's runtime need. Its own
# runtime has none to compare with.
if [ "$system" = windows ]; then echo 'check.sh: the division was not run on Windows'
else
    "${CC:-cc}" -std=c11 -O2 -Wall -Wextra "$here/divide_test.c" -o "$tmp/divide"
    "$tmp/divide"
fi

if [ "$system" = windows ] || [ -n "${WINDOWS_CC:-}" ]; then
    sh "$here/cc" -std=c11 -Wall -Wextra -c "$here/layout_test.c" -o "$tmp/layout.o"
    sh "$here/cc" -std=c11 -O1 -Wall -Wextra -Werror -c "$here/posix.c" -o "$tmp/posix.o"
    echo 'Windows headers: the types and numbers agree'
fi

awk 'BEGIN { for (i = 0; i < 1021; i++) printf "%c", i % 128 }' > "$tmp/data"
printf '\200\377\000\n\r\n\032"\\' >> "$tmp/data"
std="bytes little_endian path fs directory file_args decimal"
build() { # CC NAME
    CC=$1 OPTIMIZE=-O1 sh toolchain/build-tool.sh "$compiler" toolchain/host/host_windows_test.mkt "$tmp/$2.exe" --std "$std" --embed "$tmp/data"
    CC=$1 SANITIZE=1 OPTIMIZE=-O1 sh toolchain/build-tool.sh "$compiler" toolchain/host/host_windows_test.mkt "$tmp/$2-checked" --std "$std" --host
}
if [ "$system" != windows ] && [ -n "${WINDOWS_CC:-}" ]; then
    build "$root/$here/cc" linked
    echo 'Windows programs: compiled and linked, NOT RUN'
fi
case $system in
    windows) build "$root/$here/cc" test ;;
    macos) build "$root/$here/stand_in/cc" test; echo 'Windows calls: a stand-in, NOT RUN on Windows' ;;
    *) echo 'Windows programs: NOT RUN'; exit ;;
esac
for name in test.exe test-checked; do
    program=$tmp/$name
    mkdir "$tmp/work"
    HOST_CASE='a\b' HOST_GONE=1 "$program" "$tmp/work" > "$tmp/got"
    cat "$tmp/got"
    grep -q '^[1-9][0-9]* results as expected, 0 others$' "$tmp/got"
    rm -r "$tmp/work"
    status=0
    last=$("$program" exit) || status=$?
    [ "$status" = 7 ] && [ "$last" = 'last words' ]
    "$program" errors > "$tmp/out" 2> "$tmp/err"
    printf '3\nout3\n' | cmp - "$tmp/out"
    printf 'outerrerr' | cmp - "$tmp/err"
done
"$tmp/test.exe" embedded > "$tmp/copy"
{ cat "$tmp/data"; echo 0; } | cmp - "$tmp/copy"
[ "$("$tmp/test-checked" embedded)" = -2 ]
echo 'Windows host calls: two builds, an exit status, streams and an embedded file'
