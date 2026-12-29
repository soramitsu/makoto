#!/bin/sh
# Host controls. Only run.ps1 compares against the independent Windows SDK.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
root=$(CDPATH='' cd -- "$here/../../../.." && pwd)
src=$root/crates/makoto-cgen/src
windows=$src/recipe/windows
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/sdk_cases
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
reject() {
    rc=0
    "$bin" "$@" >partial 2>error || rc=$?
    test "$rc" = 1
    test ! -s partial
    test -s error
}

"$bin" policy "$windows"
"$bin" local "$windows" "$here" >local.c
"$bin" sdk "$windows" "$here" >sdk.c
grep -q '^#include <windows.h>' sdk.c
mkdir edited
cp "$windows"/*.def "$windows"/services.c "$windows"/fs.h "$windows"/net.h \
    "$windows"/scheduler.h "$windows"/provider-imports.txt edited/
sed '/^KERNEL32.dll QueryPerformanceFrequency$/d' "$windows/provider-imports.txt" >edited/provider-imports.txt
reject policy edited
cp "$windows/provider-imports.txt" edited/
printf 'LIBRARY SHELL32.dll\nEXPORTS\n    QueryPerformanceFrequency\n' >edited/extra.def
reject policy edited
printf 'LIBRARY KERNEL32.dll\nEXPORTS\n    QueryPerformanceFrequency\n' >edited/extra.def
"$bin" policy edited
printf '    getaddrinfo\n' >>edited/ws2_32.def
reject policy edited
cp "$windows/ws2_32.def" edited/
sed 's/0x1040/0x40/g; s/flags |= 0x80000000;/flags |= 0;/' "$windows/fs.h" >edited/fs.h
sed 's/hints.protocol = 6;/hints.protocol = 17;/' "$windows/net.h" >edited/net.h
"$bin" local edited "$here" >changed.c
"$bin" sdk edited "$here" >same.c
cmp sdk.c same.c
for pair in '0x40:OBJ_DONT_REPARSE | OBJ_CASE_INSENSITIVE' '0:FILE_FLAG_WRITE_THROUGH' '17:IPPROTO_TCP'; do
    slot=$(grep -F ")(${pair#*:});" sdk.c | cut -d' ' -f5)
    grep -Fq " $slot = (unsigned long long)(${pair%%:*});" changed.c
done
sed 's|hints.protocol = 6;|/* hints.protocol = 6; */|' "$windows/net.h" >edited/net.h
reject local edited "$here"
cp "$windows/net.h" edited/
sed 's/QueryPerformanceFrequency/QueryPerformanceCounter/' "$windows/services.def" >edited/services.def
reject local edited "$here"

unset CPATH C_INCLUDE_PATH INCLUDE
for arch in aarch64 x86_64; do
    "${CLANG:-clang}" --no-default-config "--target=$arch-pc-windows-msvc" -std=c11 \
        -x c local.c -S -emit-llvm -o local.ll -ffreestanding -nostdinc \
        -I "$windows/include" -I "$windows" -I "$src"
    # Normalize only the two attributes the independent SDK may omit.
    sed 's/dllimport /dso_local /g; s/ noundef//g' local.ll >normalized.ll
    "$bin" compare "$windows" "$here" "$arch" local.ll normalized.ll >summary
    grep -Fxq "$arch Windows SDK matches 76 import signatures and 304 ABI observations" summary
    for change in 's/-pc-windows-msvc/-pc-linux/' 's/@mk_abi_0 /@mk_abi_1 /' \
        '/^@mk_abi_0 /s/i64 4,/i64 undef,/' 's/@GetOverlappedResult(/@Other(/'; do
        sed "$change" local.ll >bad.ll
        reject compare "$windows" "$here" "$arch" bad.ll normalized.ll
    done
    sed '/^declare .*@GetOverlappedResult(/s/i32/i64/g' local.ll >bad.ll
    reject compare "$windows" "$here" "$arch" bad.ll normalized.ll
    grep -q '^GetOverlappedResult: services ' error
    sed '/^@mk_abi_0 /s/i64 4,/i64 36,/' local.ll >bad.ll
    reject compare "$windows" "$here" "$arch" bad.ll normalized.ll
    grep -Fq 'sizeof(DWORD): services 36, SDK 4' error
done
echo 'Checked both freestanding targets, source literals, import policy and LLVM mutations.'
