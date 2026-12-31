#!/bin/sh
# Build a Makoto program whose modules live in several source directories.
#   build-tool.sh COMPILER MAIN.mkt NEW_PROGRAM [--tests NEW_TESTS] \
#       [--std "NAME ..."] [--host] [--embed FILE] [--] MODULE_PATH ...
# A MODULE_PATH names a source without its extension, such as
# toolchain/image/image. Companions beside it are included. The last path
# component is the module name, so names must be unique in one program.
# --host adds toolchain/host and connects its operating system calls.
# --embed puts the bytes of FILE into the program for host_calls::sys_embedded.
# With MAKOTO_TOOL_SOURCES=FILE nothing is built. The paths of the sources of
# the program are added to FILE, one on each line.
set -eu
usage() { echo "usage: build-tool.sh COMPILER MAIN.mkt NEW_PROGRAM [--tests NEW_TESTS] [--std NAMES] [--host] [--embed FILE] [--] MODULE_PATH ..." >&2; exit 2; }
[ "$#" -ge 3 ] || usage
compiler=$1
main=$2
out=$3
shift 3
tests=
standard=
host=
embedded=
while [ "$#" -gt 0 ]; do
    case "$1" in
        --tests) [ "$#" -ge 2 ] || usage; tests=$2; shift 2 ;;
        --std) [ "$#" -ge 2 ] || usage; standard="$standard $2"; shift 2 ;;
        --host) host=1; shift ;;
        --embed) [ "$#" -ge 2 ] || usage; embedded=$2; host=1; shift 2 ;;
        --) shift; break ;;
        -*) usage ;;
        *) break ;;
    esac
done
sources=${MAKOTO_TOOL_SOURCES:-}
for path in "$out" ${tests:+"$tests"}; do
    if [ -e "$path" ] || [ -L "$path" ]; then echo "build-tool.sh: $path exists" >&2; exit 2; fi
done
[ "$out" != "$tests" ] || usage
if [ -n "$embedded" ] && [ ! -s "$embedded" ]; then echo "build-tool.sh: nothing to embed in $embedded" >&2; exit 2; fi
root=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-tool.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$tmp/src"

# The package resolver gives standard modules these names. Only paths are
# renamed: the text of a string literal and a comment stay as written.
rename_std() {
    LC_ALL=C awk '
        !index($0, "std::") { print; next }
        {
            out = ""; quoted = 0; n = length($0); i = 1
            while (i <= n) {
                c = substr($0, i, 1)
                if (quoted) {
                    if (c == "\\") { out = out substr($0, i, 2); i += 2; continue }
                    if (c == "\"") quoted = 0
                } else if (c == "\"") quoted = 1
                else if (c == "\047" && substr($0, i, 3) == "\047\"\047") { out = out substr($0, i, 3); i += 3; continue }
                else if (substr($0, i, 2) == "//") { out = out substr($0, i); break }
                else if (substr($0, i, 5) == "std::") { out = out "__std_"; i += 5; continue }
                out = out c; i++
            }
            print out
        }' "$1"
}
copy_module() {
    case "$2" in ''|main|*[!a-zA-Z_0-9]*) echo "build-tool.sh: bad module name $2" >&2; exit 2 ;; esac
    if [ ! -f "$1.mkt" ]; then echo "build-tool.sh: missing $1.mkt" >&2; exit 2; fi
    if [ -e "$tmp/src/$2.mkt" ]; then echo "build-tool.sh: two modules named $2" >&2; exit 2; fi
    for ext in .mkt .spec.mkt .proof.mkt; do
        [ -f "$1$ext" ] || continue
        if [ -n "$sources" ]; then echo "${1#"$root/"}$ext" >> "$tmp/sources"
        else rename_std "$1$ext" > "$tmp/src/$2$ext"; fi
    done
    echo "mod $2;" >> "$tmp/src/main.mkt"
    names="$names $2"
}
names=
: > "$tmp/src/main.mkt"
for name in $standard; do copy_module "$root/std/$name" "__std_$name"; done
if [ -n "$host" ]; then
    copy_module "$root/toolchain/host/host_calls" host_calls
    copy_module "$root/toolchain/host/host" host
fi
for path do copy_module "$path" "${path##*/}"; done
if [ -n "$sources" ]; then
    echo "${main#"$root/"}" >> "$tmp/sources"
    cat "$tmp/sources" >> "$sources"
    exit
fi
rename_std "$main" >> "$tmp/src/main.mkt"
# Every module name passed the check in copy_module.
sh "$root/toolchain/input.sh" "$tmp/src" $names > "$tmp/in"
"$compiler" < "$tmp/in" > "$tmp/program.c"
if [ -n "$host" ]; then
    mv "$tmp/program.c" "$tmp/unbound.c"
    sh "$root/toolchain/host/bind.sh" "$tmp/unbound.c" "$tmp/program.c"
fi

set -- -std=c11 "${OPTIMIZE:--O2}" -fwrapv -fno-strict-aliasing -Werror=return-type \
    -Werror=incompatible-pointer-types
if [ -n "$host" ]; then set -- "$@" -I "$root/toolchain/host"; fi
if [ -n "$embedded" ]; then
    od -An -v -tu1 "$embedded" | sed 's/[0-9][0-9]*/&,/g' > "$tmp/embedded.inc"
    set -- "$@" "-DHOST_EMBEDDED_FILE=\"$tmp/embedded.inc\""
fi
if [ "${SANITIZE:-0}" = 1 ]; then
    set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
fi
if [ -n "$tests" ]; then
    "${CC:-cc}" "$@" -DMAKOTO_TEST "$tmp/program.c" -o "$tests" &
    tests_pid=$!
fi
"${CC:-cc}" "$@" "$tmp/program.c" -o "$out"
if [ -n "$tests" ]; then wait "$tests_pid"; fi
