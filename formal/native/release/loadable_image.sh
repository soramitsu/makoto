#!/bin/sh
# Isolate system signing and dyld from the byte-only Makoto comparison.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
usage() {
    echo "usage: $0 --reference IMAGE --candidate IMAGE --reference-receipt FILE --reference-receipt-sha256 SHA256 --out FILE"
    exit "$1"
}
reference='' candidate='' receipt='' digest='' out=''
while [ "$#" -gt 0 ]; do
    case $1 in
        -h|--help) usage 0 ;;
    esac
    [ "$#" -ge 2 ] || usage 2 >&2
    case $1 in
        --reference) reference=$2 ;;
        --candidate) candidate=$2 ;;
        --reference-receipt) receipt=$2 ;;
        --reference-receipt-sha256) digest=$2 ;;
        --out) out=$2 ;;
        *) usage 2 >&2 ;;
    esac
    shift 2
done
for arg in "$reference" "$candidate" "$receipt" "$digest" "$out"; do
    [ -n "$arg" ] || usage 2 >&2
done
tmp=$(mktemp -d "${TMPDIR:-/tmp}/norito-load-identity.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
pending=''
trap 'rm -rf "$tmp"; if [ -n "$pending" ]; then rm -f "$pending"; fi' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$tmp/reference" "$tmp/candidate" "$tmp/checker"
a=$tmp/reference/library.dylib
b=$tmp/candidate/library.dylib
cat <"$reference" >"$a"
cat <"$candidate" >"$b"
cat <"$receipt" >"$tmp/receipt"
cp -R "$here/../image/Kamotsu.toml" "$here/../image/src" "$tmp/checker/"
# Record the launcher and the exact checker sources used in this run.
export LC_ALL=C
cat "$here/loadable_image.sh" "$tmp/checker/Kamotsu.toml" "$tmp/checker/src/"*.mkt >"$tmp/source"
hash=$(shasum -a 256 "$tmp/source")
"${KAMOTSU:-kamotsu}" --package "$tmp/checker" build >&2
"$tmp/checker/target/debug/image" loader "$a" "$b" "$tmp/receipt" "$digest" >"$tmp/report"
/usr/bin/codesign --verify --strict "$a"
/usr/bin/codesign --verify --strict "$b"
# As with the original isolated loader, no mutations are executed.
cc -x c - -o "$tmp/probe" <<'C'
#include <dlfcn.h>
#include <stdio.h>
int main(int argc, char **argv) {
    if (argc != 2) return 2;
    if (dlopen(argv[1], RTLD_NOW | RTLD_LOCAL)) return 0;
    fprintf(stderr, "%s\n", dlerror());
    return 1;
}
C
"$tmp/probe" "$b"
mkdir -p "$(dirname "$out")"
pending=$(mktemp "$out.XXXXXXXX")
jq -aS --arg hash "${hash%% *}" '. + {check_source_sha256:$hash, darwin_load:"dlopen passed",
    signature_check:"codesign --verify --strict passed for both images"}' "$tmp/report" >"$pending"
[ ! -d "$out" ]
mv -f "$pending" "$out"
pending=''
jq -er .image_sha256 "$tmp/report"
