#!/bin/sh
# ABI checks, exact C sources and observer instrumentation without an Arm object.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if test "$#" = 0; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin="$dir/target/debug/mops_observer"
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$dir"
reset=$here/../scalar_samples/fixtures
cat "$reset/model.c" "$here/fixtures/options.h" >model.c
cp "$here/fixtures/rts.c" .
reject() {
    rc=0
    "$bin" "$@" >out 2>err || rc=$?
    test "$rc" = 1 && test ! -s out && test -s err || exit 1
}
digest() {
    shasum -a 256 "$1" | cut -c1-64
}

"$bin" driver "$here/driver.c.in" "$reset/abi.h" model.c >driver.c
"$bin" driver "$here/choices.c.in" "$reset/abi.h" model.c >choices.c
"$bin" instrument "$here/access.c.in" rts.c >access.c
test "$(digest driver.c)" = d841ae0ed0c7cef46319a99ad49b5a35aa935026a15a7633544740e745d1717d
test "$(digest choices.c)" = 4d2df201892d00ad511380023a6ec8c862c8322cf6ec748a21d46896d340c7d4
test "$(digest access.c)" = b7dfac3f4a929a7b9dbfe93b6d926da5cef91e388f35d5d4d70c2ab31f1824f4

# Leading whitespace breaks the complete-line requirement.
i=2
while test "$i" -le 30; do
    sed "s/^uint64_t zR$i;/ uint64_t zR$i;/" model.c >bad
    reject driver "$here/driver.c.in" "$reset/abi.h" bad
    i=$((i+1))
done
while IFS= read -r decl; do
    grep -vFx "$decl" model.c >bad
    reject driver "$here/choices.c.in" "$reset/abi.h" bad
done <"$here/fixtures/options.h"
for name in write_mem read_mem write_tag_bool read_tag_bool; do
    sed "s/$name(/wrong(/" rts.c >bad
    reject instrument "$here/access.c.in" bad
    grep "$name(" rts.c | cat rts.c - >bad
    reject instrument "$here/access.c.in" bad
done
for token in ABI DECLARATIONS REGS; do
    sed "s/@$token@//" "$here/driver.c.in" >bad
    reject driver bad "$reset/abi.h" model.c
    cp "$here/driver.c.in" bad
    printf '@%s@\n' "$token" >>bad
    reject driver bad "$reset/abi.h" model.c
done
echo 'Checked two drivers, four observed runtime operations and 50 negative controls.'
