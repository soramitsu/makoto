#!/bin/sh
# Check both source digests and the independent, original unified diff.
# Read only sail.c from the pinned source release.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
archive=${MAKOTO_SAIL019:?Set MAKOTO_SAIL019 to the pinned sail-0.19.tbz}
test "$(shasum -a 256 "$archive" | cut -d' ' -f1)" = 5458e69ac0a5d9f52738d1946509c501897f5487accb9610b1f20c30305d23e0
tar -xOf "$archive" sail-0.19/lib/sail.c >"$tmp/sail.c"
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/a32_runtime
else
    bin=$1
fi
test "$(shasum -a 256 "$tmp/sail.c" | cut -d' ' -f1)" = d5770a018f6fe7b4dae2eea68c1bbd807b1f3176009d91df33adc9f442bacb52
"$bin" repair "$tmp/sail.c" >"$tmp/fixed"
"$bin" patch "$tmp/sail.c" >"$tmp/patch"
test "$(shasum -a 256 "$tmp/fixed" | cut -d' ' -f1)" = 6039a7dea71d6d06f95578187aa64555a515c1330c98d05a770eefe6370a331f
test "$(shasum -a 256 "$tmp/patch" | cut -d' ' -f1)" = 2d7ff882c0f6f76b102a1b50e1edbb7650822985e2fdc703e3afc7790ef76621
test "$("$bin" validate "$tmp/fixed")" = ok
reject() {
    if "$bin" "$1" "$2" >"$tmp/reply" 2>"$tmp/error"; then
        echo "Unexpected acceptance of $1 input" >&2
        exit 1
    else
        test "$?" = 1
    fi
    test ! -s "$tmp/reply"
    grep -q 'different Sail' "$tmp/error"
}
reject validate "$tmp/sail.c"
reject repair "$tmp/fixed"
reject patch "$tmp/fixed"
printf ' ' >>"$tmp/sail.c"
printf ' ' >>"$tmp/fixed"
reject repair "$tmp/sail.c"
reject patch "$tmp/sail.c"
reject validate "$tmp/fixed"
echo 'Matched Sail 0.19 source, repaired source and patch. Refused six controls.'
