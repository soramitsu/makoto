#!/bin/sh
# Compile the C runtime and check what it imports.
#   sh build.sh OUTPUT.o [SOURCE.c]
# SOURCE is runtime.c by default. tests/faults.c gives the runtime that
# prints the class and position of a fault. The same source and tools give
# the same object, wherever it is built.
case ${1-} in --clean) shift ;; *) exec /usr/bin/env -i TMPDIR="${TMPDIR:-/tmp}" /bin/sh -p -- "$0" --clean "$@" ;; esac
set -eu
PATH=/usr/bin:/bin:/usr/sbin:/sbin LC_ALL=C
export PATH LC_ALL
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd -P)
. "$here/common.sh"
[ "$#" -eq 1 ] || [ "$#" -eq 2 ] || { sed -n '2,6s/^# *//p' "$here/build.sh" >&2; exit 2; }
for file do
    shift
    case $file in -*) file=./$file ;; esac
    set -- "$@" "$file"
done
source=${2:-$here/runtime.c}
[ -f "$source" ] || { echo "native runtime: no source $source" >&2; exit 2; }
case $1 in *.o) ;; *) echo "native runtime: the output $1 does not end in .o" >&2; exit 2 ;; esac
[ ! -d "$1" ] || { echo "native runtime: $1 is a directory" >&2; exit 2; }
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-runtime.XXXXXXXX")
new=$1.new.$$
trap 'rm -rf "$tmp" "$new"' EXIT
trap 'exit 1' HUP INT TERM

# Without builtins the object calls the functions that the source names, so
# the list of imports does not depend on the optimizer.
clean cc -std=c11 -O2 -Wall -Wextra -Werror -mmacosx-version-min="$target" \
    -fno-builtin -D_FORTIFY_SOURCE=0 -fno-stack-protector -fno-common \
    -fno-unwind-tables -fvisibility=hidden -c "$source" -o "$tmp/runtime.o"
symbols "$tmp/runtime.o" "$source" imports.txt
cp "$tmp/runtime.o" "$new"
mv -f "$new" "$1"
