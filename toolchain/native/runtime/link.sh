#!/bin/sh
# Link a native program with the C runtime.
#   sh link.sh PROGRAM.o RUNTIME.o OUTPUT
# The objects may import only what programs.txt and imports.txt list. The
# program has only the sections in sections.txt, and it defines _mk_entry
# and no other external symbol. The system linker runs twice, in different
# directories and with different names. Unless both results are identical,
# nothing is written. A refusal leaves an earlier OUTPUT as it was.
case ${1-} in --clean) shift ;; *) exec /usr/bin/env -i TMPDIR="${TMPDIR:-/tmp}" /bin/sh -p -- "$0" --clean "$@" ;; esac
set -eu
PATH=/usr/bin:/bin:/usr/sbin:/sbin LC_ALL=C
export PATH LC_ALL
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd -P)
. "$here/common.sh"
[ "$#" -eq 3 ] || { sed -n '2,8s/^# *//p' "$here/link.sh" >&2; exit 2; }
for file do
    shift
    case $file in -*) file=./$file ;; esac
    set -- "$@" "$file"
done
for file in "$1" "$2"; do
    [ -f "$file" ] || { echo "native runtime: no object $file" >&2; exit 2; }
done
[ ! -d "$3" ] || { echo "native runtime: $3 is a directory" >&2; exit 2; }
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-link.XXXXXXXX")
new=$3.new.$$
trap 'rm -rf "$tmp" "$new"' EXIT
trap 'exit 1' HUP INT TERM

# Check, hash and link the same copy of each object.
mkdir "$tmp/first" "$tmp/the second"
cp "$1" "$tmp/first/program.o"
cp "$2" "$tmp/first/runtime.o"
cp "$tmp/first/program.o" "$tmp/the second/other program.o"
cp "$tmp/first/runtime.o" "$tmp/the second/other runtime.o"
# A program that defined _fwrite, say, would receive the runtime's calls.
symbols "$tmp/first/program.o" "$1" programs.txt _mk_entry
symbols "$tmp/first/runtime.o" "$2" imports.txt
sections "$tmp/first/program.o" "$1"

# The linker drops some of what an object says, such as the exact target of
# an ADRP whose page stays the same. The digests bind every byte.
(cd "$tmp/first" && clean shasum -a 256 program.o runtime.o) > "$tmp/objects"

linker=$(clean xcrun --find ld)
sdk=$(clean xcrun --show-sdk-path)
version=$(clean xcrun --show-sdk-version)
# -final_output fixes the identifier of the signature, which is otherwise
# the name of the output. The objects cannot add libraries by themselves.
link() {
    clean "$linker" -arch arm64 -platform_version macos "$target" "$version" -syslibroot "$sdk" \
        -final_output makoto -no_deduplicate -ignore_auto_link -fatal_warnings \
        -sectcreate __TEXT __objects "$tmp/objects" -o "$1" "$2" "$3" -lSystem > "$tmp/log" 2>&1 ||
        { cat "$tmp/log" >&2; refuse 'the objects do not link'; }
}
link "$tmp/first/program" "$tmp/first/program.o" "$tmp/first/runtime.o"
link "$tmp/the second/another name" "$tmp/the second/other program.o" "$tmp/the second/other runtime.o"
cmp -s "$tmp/first/program" "$tmp/the second/another name" ||
    refuse 'two links of the same objects differ'
cp "$tmp/first/program" "$new"
mv -f "$new" "$3"
