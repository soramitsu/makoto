#!/bin/sh
# Compile the C runtime for Linux and check what it imports.
#   sh build.sh SYSROOT OUTPUT.o [SOURCE.c]
# SOURCE is ../runtime/runtime.c by default, the same file as for macOS.
# ../runtime/tests/faults.c gives the runtime that prints the class and
# position of a fault. The same source and tools give the same object,
# wherever it is built.
case ${1-} in --clean) shift ;; *) exec /usr/bin/env -i TMPDIR="${TMPDIR:-/tmp}" /bin/sh -p -- "$0" --clean "$@" ;; esac
set -eu
PATH=/usr/bin:/bin:/usr/sbin:/sbin LC_ALL=C
export PATH LC_ALL
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd -P)
. "$here/common.sh"
[ "$#" -eq 2 ] || [ "$#" -eq 3 ] || { sed -n '2,7s/^# *//p' "$here/build.sh" >&2; exit 2; }
for file do
    shift
    case $file in -*) file=./$file ;; esac
    set -- "$@" "$file"
done
sysroot "$1"
source=${3:-$here/../runtime/runtime.c}
[ -f "$source" ] || { echo "native linux: no source $source" >&2; exit 2; }
case $2 in *.o) ;; *) echo "native linux: the output $2 does not end in .o" >&2; exit 2 ;; esac
[ ! -d "$2" ] || { echo "native linux: $2 is a directory" >&2; exit 2; }
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-runtime.XXXXXXXX")
new=$2.new.$$
trap 'rm -rf "$tmp" "$new"' EXIT
trap 'exit 1' HUP INT TERM

# musl declares getchar_unlocked and the signals only for POSIX. Without
# builtins the object calls the functions that the source names, so the
# list of imports does not depend on the optimizer.
compile -D_POSIX_C_SOURCE=200809L -O2 -Wall -Wextra -Werror -Wdate-time -fno-builtin \
    -fno-stack-protector -fno-common -fno-ident -fno-unwind-tables -fno-asynchronous-unwind-tables \
    -fvisibility=hidden "$source" -o "$tmp/runtime.o"
symbols "$tmp/runtime.o" "$source" imports.txt
cp "$tmp/runtime.o" "$new"
mv -f "$new" "$2"
