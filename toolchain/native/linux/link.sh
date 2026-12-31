#!/bin/sh
# Link a native program for Linux with the C runtime and musl.
#   sh link.sh SYSROOT PROGRAM.o RUNTIME.o OUTPUT
# The objects may import only what programs.txt and imports.txt list. The
# program has only the sections in sections.txt, and it defines mk_entry
# and no other external symbol. LLD runs twice, in different directories
# and with different names. Unless both results are identical, nothing is
# written. A refusal leaves an earlier OUTPUT as it was.
case ${1-} in --clean) shift ;; *) exec /usr/bin/env -i TMPDIR="${TMPDIR:-/tmp}" /bin/sh -p -- "$0" --clean "$@" ;; esac
set -eu
PATH=/usr/bin:/bin:/usr/sbin:/sbin LC_ALL=C
export PATH LC_ALL
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd -P)
. "$here/common.sh"
[ "$#" -eq 4 ] || { sed -n '2,8s/^# *//p' "$here/link.sh" >&2; exit 2; }
for file do
    shift
    case $file in -*) file=./$file ;; esac
    set -- "$@" "$file"
done
sysroot "$1"
for file in "$2" "$3"; do
    [ -f "$file" ] || { echo "native linux: no object $file" >&2; exit 2; }
done
[ ! -d "$4" ] || { echo "native linux: $4 is a directory" >&2; exit 2; }
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-link.XXXXXXXX")
new=$4.new.$$
trap 'rm -rf "$tmp" "$new"' EXIT
trap 'exit 1' HUP INT TERM

# Check, hash and link the same copy of each object.
mkdir "$tmp/first" "$tmp/the second"
cp "$2" "$tmp/first/program.o"
cp "$3" "$tmp/first/runtime.o"
# A program that defined fwrite, say, would receive the runtime's calls.
symbols "$tmp/first/program.o" "$2" programs.txt mk_entry
symbols "$tmp/first/runtime.o" "$3" imports.txt
sections "$tmp/first/program.o" "$2"

# The linker drops some of what an object says, and it takes from libc.a
# only what the program needs. The digests bind every byte of the inputs.
(
    cd "$tmp/first" && digest program.o runtime.o
    cd "$root/lib" && for name in $(grep -v '^objects$' "$root/order"); do digest "$name"; done
) > "$tmp/objects"
{
    echo '.section .makoto.objects,"a",%progbits'
    sed 's/.*/.ascii "&\\n"/' "$tmp/objects"
    echo '.section .note.GNU-stack,"",%progbits'
} > "$tmp/objects.s"
assemble "$tmp/objects.s" "$tmp/first/objects.o"
for name in program runtime objects; do cp "$tmp/first/$name.o" "$tmp/the second/other $name.o"; done

link() {
    join "$1" "$2" "$3" "$4" > "$tmp/log" 2>&1 || { cat "$tmp/log" >&2; refuse 'the objects do not link'; }
}
link "$tmp/first/program" "$tmp/first/program.o" "$tmp/first/runtime.o" "$tmp/first/objects.o"
link "$tmp/the second/another name" "$tmp/the second/other program.o" "$tmp/the second/other runtime.o" "$tmp/the second/other objects.o"
cmp -s "$tmp/first/program" "$tmp/the second/another name" ||
    refuse 'two links of the same objects differ'
image "$tmp/first/program" "$4"
cp "$tmp/first/program" "$new"
mv -f "$new" "$4"
