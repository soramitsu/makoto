#!/bin/sh
# Compare a real executable and dylib against independent Darwin linker
# observations. The modified fixtures are inputs only and never run.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/test-image.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
"${KAMOTSU:-kamotsu}" --package "$tmp" build
check=$tmp/target/debug/image
cd "$tmp"
cat > fixture.c <<'C'
extern int puts(const char *);
__attribute__((noinline)) int mk_fn0(void) { return 42; }
__attribute__((noinline)) int mk_fn2(void) { return puts("fixture"); }
int (*const makoto_core_entries[])(void) = {mk_fn0, 0, mk_fn2};
int main(void) { return mk_fn0(); }
C
cc -arch arm64 -Wl,-no_fixup_chains -Wl,-export_dynamic fixture.c -o fixture
cc -arch arm64 -Wl,-no_fixup_chains -dynamiclib fixture.c -o fixture.dylib
cc -arch arm64 -Wl,-fixup_chains fixture.c -o chained
reject() {
    if "$check" "$@" >out 2>err || [ -s out ] || ! grep -Eq 'expected a linked arm64|invalid or unsupported' err; then
        echo "Wrong rejection for $*" >&2
        cat err >&2
        exit 1
    fi
}
symbol() {
    value=$(awk -v key="$1" '$3 == key {print $1}' names)
    [ -n "$value" ] && printf '%d' "0x$value"
}
echo '{"fns": [{"intrinsic":null}, {"intrinsic":"builtin"}, {"intrinsic":null}]}' > core
for file in fixture fixture.dylib; do
    nm "$file" > names
    "$check" index "$file" > index
    grep -q '"functions":\[\[' index
    [ "$("$check" export "$file" _makoto_core_entries)" = "$(symbol _makoto_core_entries)" ]
    [ "$("$check" entries "$file" core)" = "[[0,$(symbol _mk_fn0)],[2,$(symbol _mk_fn2)]]" ]
    reject export "$file" _missing
done
"$check" layout chained > layout
grep -Eq '"entry":[1-9]' layout
reject index chained
reject layout fixture.dylib
for json in '{' '{}' '{"fns":[{}]}' '{"fns":[{"intrinsic":true}]}' \
            '{"fns":[{"intrinsic":null},{"intrinsic":null}]}'; do
    echo "$json" > wrong
    reject entries fixture.dylib wrong
done
head -c 31 fixture.dylib > truncated
reject index truncated
otool -l fixture.dylib > commands
# Change one byte and require an ordinary diagnostic, not a trap.
damage() {
    [ -n "$1" ]
    cp fixture.dylib damaged
    printf "$2" | dd of=damaged bs=1 seek="$1" conv=notrunc 2>/dev/null
}
for pos in 0 4 12 16 20 36; do
    damage "$pos" '\377'
    reject index damaged
    if [ "$pos" = 0 ]; then grep -q 'expected a linked arm64' err; fi
done
for key in rebase_off bind_off; do
    damage "$(awk -v key="$key" '$1 == key {print $2}' commands)" '\377'
    reject index damaged
done
damage "$(awk '$2 == "LC_FUNCTION_STARTS" {f=1} f && $1 == "dataoff" {print $2;exit}' commands)" '\001'
reject index damaged
damage "$(awk '$1 == "export_off" {print $2}' commands)" '\177'
reject export damaged _makoto_core_entries
reject entries damaged core
table=$(symbol _makoto_core_entries)
for pos in "$table" "$((table+8))" "$((table+16))"; do
    damage "$pos" '\377'
    "$check" index damaged > index
    reject entries damaged core
done
echo "Mach-O layout, functions, exports, fixups and Core entry checks passed"
