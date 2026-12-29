#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/arm_sources
else
    bin=$1
fi
refuse() {
    rc=0
    "$bin" "$@" >"$work/actual" 2>"$work/error" || rc=$?
    test "$rc" = 1
    test ! -s "$work/actual"
    grep -q 'different Arm source' "$work/error"
}
prefix='sail -dprofile -verbose 1 -memo_z3 -c -O'
tail='src/a.sail src/b.sail -o c/armv9'
cmd="$prefix -Oconstant_fold $tail"
test "$("$bin" recipe fixed "$cmd")" = "$cmd"
test "$("$bin" recipe no-fold "$cmd")" = "$prefix $tail"
for profile in fixed no-fold; do
    refuse recipe "$profile" "$prefix $tail"
    refuse recipe "$profile" "$prefix -Oconstant_fold -Oconstant_fold $tail"
    refuse recipe "$profile" "$prefix -Oconstant_fold_more $tail"
    refuse recipe "$profile" "$cmd -o other"
done
refuse recipe unknown "$cmd"
refuse inspect new "$work/missing"
printf 'test\n' >"$work/Makefile"
refuse inspect new "$work"
echo 'Checked both compiler pass choices, ambiguous recipes and invalid inputs.'
sha() { shasum -a 256 "$1" | cut -d' ' -f1; }
if [ -n "${MAKOTO_ARM94_OLD:-}" ]; then
    "$bin" inspect old "$MAKOTO_ARM94_OLD" >"$work/old"
    test "$(sha "$work/old")" = 5aaf255122e0a08bd3ffab88baf4303f347fd18852bb82f651274e3b88fe19ac
    refuse inspect new "$MAKOTO_ARM94_OLD"
fi
if [ -z "${MAKOTO_ARM94:-}" ]; then exit 0; fi
src=${MAKOTO_ARM94%/}
case "$src" in */src) src=${src%/src} ;; esac
dst=$work/staged
"$bin" stage new "$src" "$dst" >"$work/staged.json"
test "$(sha "$work/staged.json")" = bc3c35b9b594c6306868bfe78fdee108073a10936bbd58124d74e5980535b5ef
"$bin" inspect new "$dst" >"$work/observed.json"
cmp "$work/staged.json" "$work/observed.json"
test "$(find "$dst/src" -type f | wc -l)" -eq 22
for path in "$dst"/src/*.sail; do cmp "$path" "$src/src/${path##*/}"; done
cmp "$src/Makefile" "$dst/Makefile"
test -d "$dst/c" && test -z "$(ls -A "$dst/c")"
test ! -e "$dst/z3_problems"
"$bin" command fixed "$dst" >"$work/folded"
"$bin" command no-fold "$dst" >"$work/unfolded"
test "$(sha "$work/folded")" = edb1a46d8465ec4deda2608b894e8013117d4f99072c51b6577f946ee7aed414
test "$(sha "$work/unfolded")" = faf97c7b5d538ea166eec7be575dd90dd321500b7d608f06894f987ac2b1bd85
refuse stage new "$src" "$dst"
mkdir -p "$work/existing/src"
refuse stage new "$src" "$work/existing"
refuse inspect old "$dst"
printf ' ' >>"$dst/src/fetch.sail"
refuse inspect new "$dst"
echo 'Matched 22 sources, 17 include sites and both commands. Refused altered sources and destination reuse.'
