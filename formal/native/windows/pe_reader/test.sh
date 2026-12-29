#!/bin/sh
# Check proposals against the original eight projections, then replay each
# invalid fixture. Only the independently generated cases supply PE bytes.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
build() {
    mkdir "$work/$1"
    cp -R "$here/../$1/src" "$here/../$1/Kamotsu.toml" "$work/$1/"
    "${KAMOTSU:-kamotsu}" --package "$work/$1" build >&2
    printf '%s\n' "$work/$1/target/debug/$1"
}
if [ "$#" -eq 0 ]; then
    reader=$(build pe_reader)
else
    reader=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
if [ -z "${PE_CASES:-}" ]; then PE_CASES=$(build pe_cases); fi
cd "$work"
printf '{}' >request
"$PE_CASES" request >cases.json
refuse() {
    rc=0
    "$reader" "$@" >partial 2>error || rc=$?
    test "$rc" = 1
    test ! -s partial
    grep -q 'unexpected Windows PE layout' error
}
for arch in aarch64 x86_64; do
    jq -er --arg a "$arch" '.[$a] | to_entries[] | [.key,.value] | @tsv' cases.json >rows
    accepted=0 refused=0
    while read -r label hex; do
        printf '%s' "$hex" | xxd -r -p >image
        case "$label" in
            imports_0|imports_2|imports_3|imports_5)
                "$reader" "$arch" image >"$arch-$label.expected"
                accepted=$((accepted+1))
                ;;
            *)
                refuse "$arch" image
                refused=$((refused+1))
                ;;
        esac
    done <rows
    test "$accepted" = 4
    test "$refused" = 28
done
shasum -a 256 -c "$here/reference.sha256"
refuse unknown image
refuse x86_64 image extra
echo 'Matched eight original PE projections and rejected all 56 changed images.'
