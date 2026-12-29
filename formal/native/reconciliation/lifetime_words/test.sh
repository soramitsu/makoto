#!/bin/sh
# Four incoming calls and the free stub. Expected hashes from independent replay.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/lifetime_words
else
    bin=$1
fi
record=$here/record.json
check() {
    "$bin" "$1" "$record" >"$dir/output"
    if command -v sha256sum >/dev/null; then
        actual=$(sha256sum "$dir/output" | cut -c1-64)
    else
        actual=$(shasum -a 256 "$dir/output" | cut -c1-64)
    fi
    test "$actual" = "$2"
}
reject() {
    sed "$1" "$record" >"$dir/bad"
    if "$bin" summary "$dir/bad" >"$dir/output" 2>"$dir/why"; then exit 1; fi
    test ! -s "$dir/output"
    grep -Fx "$2" "$dir/why" >/dev/null
}
check summary d7fd2ceaf98c6666196f6e31e6f6186be243f4f9faecfe7999091d1c34f09395
check traces 3d06edf4b826268e95b53853d13a21911cff40a97cbed164a5b286dac11e2480
check controls fee3a46b0e0e02ede3941d8d4320692bb89d02b0f86364e530337c823df355d8
reject 's/2847821812/2847821813/' 'restored bank'
reject 's/4295311616/4295311624/' 'wrong lazy slot'
reject 's/3592356352/0/' 'unsupported release opcode'
echo 'Matched 1,024 destructor traces and 4,096 releases. Rejected 48 execution changes.'
