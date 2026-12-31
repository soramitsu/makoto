#!/bin/sh
# Check that an executable is what link.sh makes from two objects.
#   sh verify.sh EXECUTABLE PROGRAM.o RUNTIME.o
# The objects are linked again and every byte is compared. Status 0 means
# identical. Otherwise a message names the parts that differ. The executable
# is never run.
#
# The load commands hold the version of the SDK, and the linker decides the
# rest. So with another Xcode this script refuses an older executable, and
# only a new link with the same objects gives one that it accepts.
case ${1-} in --clean) shift ;; *) exec /usr/bin/env -i TMPDIR="${TMPDIR:-/tmp}" /bin/sh -p -- "$0" --clean "$@" ;; esac
set -eu
PATH=/usr/bin:/bin:/usr/sbin:/sbin LC_ALL=C
export PATH LC_ALL
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd -P)
. "$here/common.sh"
[ "$#" -eq 3 ] || { sed -n '2,6s/^# *//p' "$here/verify.sh" >&2; exit 2; }
for file do
    shift
    case $file in -*) file=./$file ;; esac
    set -- "$@" "$file"
done
[ -f "$1" ] || { echo "native runtime: no executable $1" >&2; exit 2; }
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-verify.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

cp "$1" "$tmp/given"
/bin/sh -p -- "$here/link.sh" --clean "$2" "$3" "$tmp/linked"
! cmp -s "$tmp/given" "$tmp/linked" || exit 0

# Name the parts from the layout of the new link. The given file may have
# another one, and then most parts differ.
clean otool -l "$tmp/linked" > "$tmp/layout"
given=$(wc -c < "$tmp/given" | tr -d ' ')
linked=$(wc -c < "$tmp/linked" | tr -d ' ')
cmp -l "$tmp/given" "$tmp/linked" 2> /dev/null | awk -v given="$given" -v linked="$linked" '
    function add(from, size, name) { if (size > 0) { low[++n] = from; high[n] = from + size; part[n] = name } }
    function kind(section) {
        if (section == "__text") return "the code"
        if (section == "__stubs" || section == "__got") return "the imports and symbols"
        if (section == "__objects") return "the digests of the objects"
        return "the data"
    }
    FILENAME != "-" {
        if ($1 == "cmdsize") commands += $2
        else if ($1 == "sectname") section = $2
        else if ($1 == "size") bytes = hex($2)
        else if ($1 == "offset" && section != "") { if ($2) add($2, bytes, kind(section)); section = "" }
        else if ($1 == "cmd") command = $2
        else if ($1 == "dataoff") at = $2
        else if ($1 == "datasize") add(at, $2, command == "LC_CODE_SIGNATURE" ? "the signature" : "the imports and symbols")
        else if ($1 == "symoff" || $1 == "stroff" || $1 == "indirectsymoff") at = $2
        else if ($1 == "nsyms") add(at, $2 * 16, "the imports and symbols")
        else if ($1 == "strsize") add(at, $2, "the imports and symbols")
        else if ($1 == "nindirectsyms") add(at, $2 * 4, "the imports and symbols")
        next
    }
    function hex(text,   i, v) {
        for (i = 3; i <= length(text); i++) v = v * 16 + index("0123456789abcdef", substr(text, i, 1)) - 1
        return v
    }
    function where(byte,   i) {
        if (byte < 32 + commands) return "the load commands"
        if (last && low[last] <= byte && byte < high[last]) return part[last]
        for (i = 1; i <= n; i++) if (low[i] <= byte && byte < high[i]) { last = i; return part[i] }
        return "the padding"
    }
    { name = where($1 - 1); if (!first) first = $1; if (!(name in seen)) { seen[name] = 1; list = list (list ? ", " : "") name } }
    END {
        if (first) printf "native runtime: refused, these parts differ: %s. The first difference is in byte %d\n", list, first
        if (given != linked) printf "native runtime: refused, the file has %d bytes instead of %d\n", given, linked
    }' "$tmp/layout" - >&2
exit 1
