#!/bin/sh
# Check that an executable for Linux is what link.sh makes from two objects.
#   sh verify.sh SYSROOT EXECUTABLE PROGRAM.o RUNTIME.o
# The objects are linked again and every byte is compared. Status 0 means
# identical. Otherwise a message names the parts that differ. The executable
# is never run. Another linker or another musl gives another executable, so
# this script refuses one that was linked with a different sysroot.
case ${1-} in --clean) shift ;; *) exec /usr/bin/env -i TMPDIR="${TMPDIR:-/tmp}" /bin/sh -p -- "$0" --clean "$@" ;; esac
set -eu
PATH=/usr/bin:/bin:/usr/sbin:/sbin LC_ALL=C
export PATH LC_ALL
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd -P)
. "$here/common.sh"
[ "$#" -eq 4 ] || { sed -n '2,7s/^# *//p' "$here/verify.sh" >&2; exit 2; }
for file do
    shift
    case $file in -*) file=./$file ;; esac
    set -- "$@" "$file"
done
sysroot "$1"
[ -f "$2" ] || { echo "native linux: no executable $2" >&2; exit 2; }
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-verify.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

cp "$2" "$tmp/given"
/bin/sh -p -- "$here/link.sh" --clean "$root" "$3" "$4" "$tmp/linked"
! cmp -s "$tmp/given" "$tmp/linked" || exit 0

# Name the parts from the layout of the new link. The given file may have
# another one, and then most parts differ.
clean "$root/bin/llvm-readelf" --sections --wide "$tmp/linked" > "$tmp/layout"
given=$(wc -c < "$tmp/given" | tr -d ' ')
linked=$(wc -c < "$tmp/linked" | tr -d ' ')
cmp -l "$tmp/given" "$tmp/linked" 2> /dev/null | awk -v given="$given" -v linked="$linked" '
    function hex(text,   i, v) {
        for (i = 1; i <= length(text); i++) v = v * 16 + index("0123456789abcdef", substr(text, i, 1)) - 1
        return v
    }
    function kind(name) {
        if (name == ".text" || name == ".init" || name == ".fini") return "the code"
        if (name == ".makoto.objects") return "the digests of the objects"
        if (name ~ /^\.(symtab|strtab|shstrtab|comment)$/) return "the symbols"
        return "the data"
    }
    FILENAME != "-" {
        if (!/^ *\[ *[0-9]+\]/) next
        sub(/^ *\[ *[0-9]+\] */, "")
        if ($2 == "NOBITS" || $1 == "NULL") next
        n++; low[n] = hex($4); high[n] = low[n] + hex($5); part[n] = kind($1)
        if (!first_section || low[n] < first_section) first_section = low[n]
        if (high[n] > end) end = high[n]
        next
    }
    function where(byte,   i) {
        if (byte < first_section || byte >= end) return "the headers"
        if (last && low[last] <= byte && byte < high[last]) return part[last]
        for (i = 1; i <= n; i++) if (low[i] <= byte && byte < high[i]) { last = i; return part[i] }
        return "the padding"
    }
    { name = where($1 - 1); if (!first) first = $1; if (!(name in seen)) { seen[name] = 1; list = list (list ? ", " : "") name } }
    END {
        if (first) printf "native linux: refused, these parts differ: %s. The first difference is in byte %d\n", list, first
        if (given != linked) printf "native linux: refused, the file has %d bytes instead of %d\n", given, linked
    }' "$tmp/layout" - >&2
exit 1
