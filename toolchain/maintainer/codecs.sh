#!/bin/sh
# Load the original package and compare the locked input with a second,
# explicitly framed copy of the declared modules in source order.
set -eu
export LC_ALL=C
if [ "$#" != 1 ]; then
    echo "usage: $0 EXPORTED_LIBRARIES" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
repo=$(CDPATH='' cd "$here/../.." && pwd -P)
catalog=$(CDPATH='' cd "$1" && pwd -P)
bin=${BIN:-"$repo/target/toolchain"}
pkg=$bin/makoto-package
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-codecs.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

src=$repo/libraries/conformance/codecs
for part in "$src" "$src/Kamotsu.toml" "$src/src"; do [ ! -L "$part" ]; done
driver=$work/conformance/codecs
mkdir -p "$driver" "$work/modules"
cp -R "$src/Kamotsu.toml" "$src/src" "$driver/"
"$pkg" verify-tree "$driver" 924c44f4419418aca2de7ed4bc8301ca488b5ff4659651db8fce03682a11e8fb > /dev/null
cp "$driver/src/main.mkt" "$work/modules/"
copy_export() {
    [ ! -L "$catalog/$1" ]
    cp -R "$catalog/$1" "$work/$1"
    "$pkg" verify-tree "$work/$1" "$2" > /dev/null
    cp "$work/$1/src/$1.mkt" "$work/$1/src/$1.spec.mkt" "$work/modules/"
}
copy_export hex 0614f7453f83ef7376c60436623592b1c8980dd88b48654718db4923d863e853
copy_export base64 2e4302a09f716be20c90610119b223253ea48a97de86ba598852203c4ace02b8
copy_export adler2 461da324ee196de90637d0e0c20952dd4785349894ae99451ab262fde4cdc7ef
"$pkg" freeze "$driver" "$work/driver.lock"
[ "$(cat "$work/driver.lock")" = 'makoto-seed/1 sha256:dade086f51be2e8d040a6a308280c60271a9e1f7df90a33f49339e801639b271' ]
"$pkg" locked "$driver" "$work/driver.lock" > "$work/driver.input"
sh "$here/../input.sh" "$work/modules" hex base64 adler2 > "$work/framed"
cmp "$work/framed" "$work/driver.input"
"$pkg" build-locked "$driver" "$work/driver.lock" > "$work/package.c"
[ "$(grep -c '^#\[test\]' "$work/driver.input")" -eq 8 ]

for mode in seed checked; do
    dir=$work/$mode
    mkdir "$dir" "$dir/expected"
    compiler=$bin/makoto-$mode
    "$compiler" < "$here/codecs.mkt" > "$dir/oracle.c"
    "${CC:-cc}" -std=c11 -O2 -Werror=return-type "$dir/oracle.c" -o "$dir/oracle"
    "$dir/oracle" > "$dir/expected/lines"
    "$pkg" verify-tree "$dir/expected" 52eec770a4761c854e940fd86440e4e6c32c6f52b12beda24c054f93f73e107f > /dev/null
    "$compiler" < "$work/driver.input" > "$dir/driver.c"
    if [ "$mode" = seed ]; then cmp "$dir/driver.c" "$work/package.c"; fi
    "${CC:-cc}" -std=c11 -O2 -Werror=return-type -DMAKOTO_TEST "$dir/driver.c" -o "$dir/tests"
    "$dir/tests" </dev/null
    "${CC:-cc}" -std=c11 -O2 -Werror=return-type "$dir/driver.c" -o "$dir/driver"
    "$dir/driver" </dev/null > "$dir/results"
    cmp "$dir/expected/lines" "$dir/results"
    echo "$mode passed eight codec tests and matched both hex cases, both Base64 profiles, 256 acceptance masks and three Adler-32 checksums"
done
cmp "$work/seed/results" "$work/checked/results"
