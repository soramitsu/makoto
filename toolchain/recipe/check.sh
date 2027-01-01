#!/bin/sh
# Check the native recipes.
#   check.sh [COMPILER [PART ...]]   (default target/toolchain/makoto-seed)
#   check.sh --keep DIRECTORY [COMPILER [PART ...]]
#                                    leaves its programs in a new directory
#   check.sh --built PROGRAM TESTS [PART ...]
#                                    with the programs of such a directory
#
# The module tests use stand-ins for the tools of Linux, macOS and Windows.
# They are built from copies of three modules (placed.sh) that look for the
# fixed places of those systems below one directory, which TESTS.root names.
# The unit and screen cases run on every host. Without a PART all others that
# need nothing but the system run too: on macOS with Xcode in /Applications
# its identities and builds, on Windows with LLVM in C:/Program Files the
# builds there. On Linux name the builds when clang, lld, musl-dev and
# libclang-rt-dev are installed: plain wide rebuilt selectors libc runtime
# tasks directory. windows_images and windows_services run on each host that
# has the LLVM of rc_win_tools.mkt, and only Windows starts what they build.
# provider_measure measures the provider that MAKOTO_UNIX_CRYPTO names,
# before it is qualified, on macOS and Linux (docs/unix-services.md).
#
# cases/copies.c and cases/directory.c are C from tests of the Rust recipe.
# files.c, plain.c, tasks.c, atomics.c, wide.c and bounded.c are C that the
# Rust compiler of revision 48cecfbf wrote. selectors.c is what toolchain/cgen
# makes of the Core of a program with two cases that this compiler printed.
# console.c and bounds.c come from programs in cgen/cases/behavior.txt, and
# contention-checked.c and contention-release.c from one in heap.txt there.
# The digests in reference() are of the programs that the Rust compiler
# built. They hold for one version of the Apple tools, which the recipe
# digest names.
set -eu
export LC_ALL=C
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
cd "$root"
cases=$root/toolchain/recipe/cases
tmp=$(mktemp -d "${TMPDIR:-/tmp}/recipe-check.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "recipe/check.sh: $*" >&2; exit 1; }
system=$(uname -s)
case $system in MINGW*|MSYS*|CYGWIN*) system=Windows ;; esac

if [ "${1:-}" = --built ]; then
    program=$2
    tests=$3
    shift 3
else
    made=$tmp
    if [ "${1:-}" = --keep ]; then
        mkdir "$2"
        made=$(CDPATH='' cd "$2" && pwd -P)
        shift 2
    fi
    compiler=${1:-target/toolchain/makoto-seed}
    [ "$#" -eq 0 ] || shift
    program=$made/native-recipe
    tests=$made/tests
    printf '%s\n' "$made/stand-ins" > "$tests.root"
    mkdir "$tmp/placed"
    placed() { name=$1; shift; sh toolchain/recipe/placed.sh "toolchain/recipe/$name.mkt" "$made/stand-ins" "$@" > "$tmp/placed/$name.mkt"; }
    placed rc_linux usr lib lib64 etc
    placed rc_macos Applications
    placed rc_host opt usr
    modules=toolchain/base/diag
    for name in number json text names value toml digest semver codes schema report manifest files sources policy lock; do
        modules="$modules toolchain/certify/cert_$name"
    done
    modules="$modules toolchain/sources/src_toml toolchain/sources/src_object toolchain/cgen/cg_text toolchain/cgen/cg_files"
    own= copies=
    for name in target archive base screen units host provider macos elf linux pe win_services win_provider win_tools windows native kept; do
        own="$own toolchain/recipe/rc_$name"
        if [ -f "$tmp/placed/rc_$name.mkt" ]; then copies="$copies $tmp/placed/rc_$name"; else copies="$copies toolchain/recipe/rc_$name"; fi
    done
    # Windows starts no shell script, so the tests with stand-in tools are
    # for the other systems.
    tested="archive elf pe stand_in screen"
    if [ "$system" = Windows ]; then echo "recipe/check.sh: no tests with stand-in tools on Windows" >&2; else tested="$tested windows linux host macos kept"; fi
    for name in $tested; do copies="$copies toolchain/recipe/rc_${name}_test"; done
    sh toolchain/recipe/archive.sh "$tmp/archive" toolchain/recipe/main.mkt
    standard="bytes little_endian path fs directory file_args decimal sha256 byte_index hex utf8 unicode git_tree file_snapshot file_buffer binary64 json byte_writer float_shortest"
    # The module names have no spaces. Nor has the temporary directory of the
    # copies, which placed.sh checked.
    sh toolchain/build-tool.sh "$compiler" toolchain/recipe/main.mkt "$made/placed-recipe" --tests "$tests" --embed "$tmp/archive" --std "$standard" -- $modules $copies & building=$!
    sh toolchain/build-tool.sh "$compiler" toolchain/recipe/main.mkt "$program" --embed "$tmp/archive" --std "$standard" -- $modules $own
    wait "$building"
    # The program that measures a new provider is for one part alone.
    needed=$*
    [ -n "$needed" ] || needed=$(uname -sm | sed 's/^Darwin arm64$/provider_measure/')
    case " $needed " in *" provider_measure "*)
        sh toolchain/build-tool.sh "$compiler" toolchain/recipe/rc_provider_measure.mkt "$made/provider-measure" --embed "$tmp/archive" --std "$standard" -- $modules $own ;;
    esac
fi

sha() { if command -v sha256sum >/dev/null 2>&1; then sha256sum; else shasum -a 256; fi | cut -c1-64; }
# digest DOMAIN < BYTES, as the certificates define it.
digest() { { printf 'makoto.%s.v1\0' "$1"; cat; } | sha | sed 's/^/sha256:/'; }
same() { [ "$1" = "$2" ] || fail "$3: expected $1 but found $2"; }
# refused LABEL CODE WORDS COMMAND... : it must fail with this diagnostic.
refused() {
    label=$1 code=$2 words=$3
    shift 3
    if "$@" > "$tmp/$label.refused" 2>&1; then fail "$label was accepted"; fi
    grep -qF "error[$code]: " "$tmp/$label.refused" || { cat "$tmp/$label.refused" >&2; fail "$label: expected $code"; }
    grep -F "error[$code]: " "$tmp/$label.refused" | grep -qF -- "$words" || { cat "$tmp/$label.refused" >&2; fail "$label: expected \"$words\""; }
}
array() { printf '%s' "$1" | sed 's/ /","/g; s/^/["/; s/$/"]/'; }
# The digest of the recipe in a measurement, which holds other digests in
# its inner tables.
recipe() { sed -n -e 1p "$1" | sed -e :a -e 's/:{[^{}]*}/:0/g' -e ta | sed 's/.*[{,]"digest":"\(sha256:[0-9a-f]*\)".*/\1/'; }
# What a release without the runtime says of a function outside its list, of
# one that only the runtime has, and of C that is none.
case $system in
    Darwin) outside="native artifact imports disallowed symbol _" absent_code=C0712 absent="Apple ld did not link the generated object" invalid="Apple clang did not compile the generated C" ;;
    Linux) outside="generated Linux object references an unsupported external symbol" absent_code=C0713 absent=$outside invalid="Clang did not compile the generated C for Linux" ;;
    *) outside="generated COFF object references an unsupported external symbol" absent_code=C0713 absent=$outside invalid="Clang did not produce the selected Windows COFF object" ;;
esac

# The units of the runtime in link order, then every unit that a smaller set
# of needs can compile. Needs are a sum of 1 runtime, 2 TLS, 4 cryptography
# and 8 BLS. Targets are 0 macOS, 1 Linux on ARM64 and 2 Linux on x86-64.
part_units() {
    same "" "$("$program" units 0 0 | tr -d ';\n')" "units without needs"
    "$program" units 1 0 > "$tmp/units"
    "$program" units 3 0 >> "$tmp/units"
    "$program" units 5 1 >> "$tmp/units"
    "$program" units 15 2 >> "$tmp/units"
    cat > "$tmp/units.expected" <<'EOF'
host.c;host_net.c;rt_sched.c;rt_switch_arm64.S;
host.c;host_net.c;rt_sched.c;rt_switch_arm64.S;
host.c -DMK_OPENSSL;host_net.c -DMK_TLS;rt_sched.c;rt_switch_arm64.S;
host.c;host.c -DMK_OPENSSL;host_net.c;host_net.c -DMK_TLS;rt_sched.c;rt_switch_arm64.S;
host.c -DMK_OPENSSL;host_net.c;rt_sched.c;rt_switch_arm64.S;static.c;host_crypto.c;
host.c;host.c -DMK_OPENSSL;host_crypto.c;host_net.c;rt_sched.c;rt_switch_arm64.S;static.c;
host.c -DMK_OPENSSL;host_net.c -DMK_TLS;rt_sched.c;rt_switch_x86_64.S;static.c;host_crypto.c -DMK_BLS;
host.c;host.c -DMK_OPENSSL;host_crypto.c;host_crypto.c -DMK_BLS;host_net.c;host_net.c -DMK_TLS;rt_sched.c;rt_switch_x86_64.S;static.c;
EOF
    cmp "$tmp/units.expected" "$tmp/units"
}

# C that a build accepts from its caller. `printf` spells each case. Only
# main.mkt here may start the Windows steps after the screen.
part_screen() {
    same "toolchain/recipe/main.mkt toolchain/recipe/rc_windows.mkt" "$(grep -l unscreened toolchain/*/*.mkt | paste -s -d ' ' -)" "the modules with the steps after the screen"
    for name in plain files wide atomics tasks copies; do "$program" screen < "$cases/$name.c" || fail "$name.c was refused"; done
    n=0
    while IFS= read -r text; do
        n=$((n+1))
        printf "$text" > "$tmp/good$n.c"
        "$program" screen < "$tmp/good$n.c" || fail "screen refused: $text"
    done <<'EOF'
int main(void) { return 0; }\n
#include <stdint.h>\n#include <dispatch/dispatch.h>\nint x;\n
static inline __attribute__((always_inline)) int f(void) { return 1; }\n
const char *s = "\\012\\377";\n
int f(void) { return __builtin_mul_overflow(1, 2, (int *)0); }\n
int basm;\n
EOF
    same 6 "$n" "accepted texts"
    n=0
    while IFS= read -r text; do
        n=$((n+1))
        printf "$text" > "$tmp/bad$n.c"
        refused "screen$n" C0712 "unsupported compiler input in generated C" sh -c '"$1" screen < "$2"' sh "$program" "$tmp/bad$n.c"
    done <<'EOF'
#define X 1\n
#include "stdint.h"\n
#include <sys/stat.h>\n
#include <../stdint.h>\n
int x; #pragma once\n
#embed </etc/passwd>\n
void f(void) { asm("nop"); }\n
void f(void) { __asm__("nop"); }\n
_Pragma("once")\n
__attribute__((constructor)) void f(void) {}\n
int f __attribute__((weak));\n
int x = __has_include(<stdio.h>);\n
int x = __COUNTER__;\n
??=include "x.h"\n
%%:include "x.h"\n
const char *s = "\\n";\n
const char *s = "\\u0041";\n
int a\\\nsm;\n
int caf\303\251;\n
int x;\001\n
int x;\r\n
static inline __attribute__((always_inline)) __attribute__((weak)) int f(void) { return 1; }\n
EOF
    same 22 "$n" "refused texts"
}

# The import lists of the Windows runtime as they are shipped. The module
# tests read stand-ins for them.
part_windows_lists() {
    lists=crates/makoto-cgen/src/recipe/windows
    names() { tr -d '\r' < "$1" | sed 's/^[[:space:]]*//; s/[[:space:]]*$//'; }
    dll() { names "$1" | sed -n 's/^LIBRARY //p'; }
    # only FUNCTION DLL : this library lists it and no other does.
    only() {
        found=
        for list in "$lists"/*.def; do if names "$list" | grep -qxF "$1"; then found="$found$(dll "$list" | tr a-z A-Z) "; fi; done
        same "${2:+$2 }" "$found" "the libraries that list $1"
    }
    only send WS2_32.DLL
    only CreateThread KERNEL32.DLL
    only NtOpenFile NTDLL.DLL
    only CreateProcessW ""
    # A provider adds functions to the lists of the services, each to its own
    # library and none twice.
    more=$lists/provider-imports.txt
    same ws2_32.dll "$(names "$more" | sed -n 's/ inet_pton$//p' | tr A-Z a-z)" "the library of inet_pton"
    same "" "$(names "$more" | grep -i '^libcrypto' || :)" "a dynamic OpenSSL"
    # Both lists of Winsock have closesocket, and rc_win_provider::winsock
    # then leaves out the second. Neither list repeats a name itself.
    names "$lists/ws2_32.def" > "$tmp/winsock"
    names "$more" | sed -n 's/^[Ww][Ss]2_32\.dll //p' > "$tmp/more-winsock"
    for list in winsock more-winsock; do
        same "" "$(grep . "$tmp/$list" | sort | uniq -d)" "the names that $list repeats"
        same 1 "$(grep -cxF closesocket "$tmp/$list")" "closesocket in $list"
        if grep -q @ "$tmp/$list"; then fail "a Winsock function is imported by its number"; fi
    done
    same "" "$(grep -xF inet_pton "$tmp/winsock" || :)" "inet_pton among the services"
}

# A provider directory over stand-in files with a correct lock, written here
# from the pins and options themselves. Its bytes came from no OpenSSL.
#   provider DIRECTORY TARGET CRYPTO_TEXT
provider() {
    mkdir -p "$1/include/openssl" "$1/lib"
    for header in crypto.h evp.h ssl.h; do printf %s "$header" > "$1/include/openssl/$header"; done
    printf '!<arch>\n%s' "$3" > "$1/lib/libcrypto.a"
    printf '!<arch>\nssl' > "$1/lib/libssl.a"
    relock "$1" "$2"
}
relock() {
    list=crates/makoto-cgen/src/recipe/unix-provider-options.txt
    options=$(sed -n '/^#/d; s/^\* \(.*\)$/\1/p; s/^'"$2"' \(.*\)$/\1/p' "$list" | sed 's/.*/"&"/' | paste -s -d, -)
    pins=crates/makoto-cgen/src/recipe/windows/providers.json
    version=$(sed -n '/"openssl"/,/}/s/^ *"version": "\(.*\)",*$/\1/p' "$pins")
    source=$(sed -n '/"openssl"/,/}/s/^ *"sha256": "\(.*\)",*$/\1/p' "$pins")
    files=
    for path in include/openssl/crypto.h include/openssl/evp.h include/openssl/ssl.h lib/libcrypto.a lib/libssl.a; do
        files="$files${files:+,}\"$path\":\"$(digest tool < "$1/$path")\""
    done
    printf '{"files":{%s},"options":[%s],"schema":"makoto.unix-provider.v1","sources":{"openssl":{"sha256":"%s","version":"%s"}},"target":"%s"}' \
        "$files" "$options" "$source" "$version" "$2" > "$1/provider.lock"
}
naming() { printf '# a comment\n%s %s\n' "$2" "$(digest tool < "$1/provider.lock")"; }
measure() { "$program" provider "$1" "$2" < "$3"; }
qualified() { measure "$1" 0 "$2" > "$tmp/provider.out" || fail "$3 was refused"; grep -qF "\"qualified\":$4" "$tmp/provider.out" || fail "$3: expected qualified $4"; }

part_provider() {
    macos=arm64-apple-macos
    targets="$macos aarch64-unknown-linux-musl x86_64-unknown-linux-musl"
    # The three shipped lists. An import of the loader, of contexts, of the
    # hardened C library or of processes means other options of OpenSSL.
    rows() { tr -d '\r' < "crates/makoto-cgen/src/recipe/$1" | sed 's/^[[:space:]]*//; s/[[:space:]]*$//; /^#/d; /^$/d'; }
    known=$(echo "$targets" | tr ' ' '|')
    same "" "$(rows unix-providers-qualified.txt | grep -vxE "($known) sha256:[0-9a-f]{64}" || :)" "other entries among the qualified providers"
    rows macos-provider-imports.txt > "$tmp/more-imports"
    sort -c -u "$tmp/more-imports" || fail "the imports of the provider are not in order"
    same "" "$(grep -vx '_[^[:space:]]*' "$tmp/more-imports" || :)" "imports of another form"
    same "" "$(grep -E '^_dl|dyld|^_NS|context|stack_chk|_chk$|^_exec|^_posix_spawn|^_(fork|system|popen)$' "$tmp/more-imports" || :)" "imports of a provider with other options"
    sed -n 's/^const \(RUNTIME_\)*IMPORTS: .* = b"\(.*\)";$/\2/p' toolchain/recipe/rc_macos.mkt | tr ' ' '\n' > "$tmp/fixed-imports"
    grep -qx _exit "$tmp/fixed-imports" && grep -qx _write "$tmp/fixed-imports" || fail "the fixed imports have another form"
    same "" "$(grep -xF -f "$tmp/fixed-imports" "$tmp/more-imports" || :)" "imports that are listed twice"
    same "" "$(rows unix-provider-options.txt | grep -vxE "(\\*|$known) ([^ ]+|(env|configure) .*)" || :)" "options of another form"
    for target in $targets; do
        rows unix-provider-options.txt | sed -n "s/^\\* //p; s/^$target //p" > "$tmp/options"
        same 1 "$(grep -c '^configure ' "$tmp/options")" "the configurations of $target"
        for option in no-shared no-module no-dso no-engine no-autoload-config no-async -fno-stack-protector -D_FORTIFY_SOURCE=0; do
            grep -qxF -e "$option" "$tmp/options" || fail "$target is built without $option"
        done
    done
    dirs=$tmp/providers
    mkdir "$dirs"
    n=0
    for target in $targets; do
        provider "$dirs/$n" "$target" one
        naming "$dirs/$n" "$target" > "$tmp/list$n"
        measure "$dirs/$n" "$n" "$tmp/list$n" > "$tmp/provider$n" || fail "the provider of $target was refused"
        lock=$(digest tool < "$dirs/$n/provider.lock")
        grep -qF "\"provider\":{\"lock\":\"$lock\",\"qualified\":true,\"target\":\"$target\"}" "$tmp/provider$n" || fail "the measurement of $target"
        # The shipped list names no provider yet.
        measure "$dirs/$n" "$n" crates/makoto-cgen/src/recipe/unix-providers-qualified.txt | grep -qF '"qualified":false' || fail "the shipped list"
        other=$(((n+1)%3))
        refused "foreign$n" C0721 "is for $target, not for" measure "$dirs/$n" "$other" "$tmp/list$n"
        n=$((n+1))
    done
    # An entry counts for its own target and whole digest only.
    sed "s/$macos/aarch64-unknown-linux-musl/" "$tmp/list0" > "$tmp/l1"
    sed 's/^arm64/# arm64/' "$tmp/list0" > "$tmp/l2"
    sed 's/sha256:.*/sha256:/' "$tmp/list0" > "$tmp/l3"
    : > "$tmp/l4"
    for i in 1 2 3 4; do qualified "$dirs/0" "$tmp/l$i" "list $i" false; done
    # A correct lock over other bytes is no provider for releases.
    provider "$dirs/substitute" "$macos" substitute
    qualified "$dirs/substitute" "$tmp/list0" "the substitute" false

    changed() {
        name=$1 words=$2 change=$3
        provider "$dirs/$name" "$macos" one
        (cd "$dirs/$name" && eval "$change")
        refused "$name" C0712 "$words" measure "$dirs/$name" 0 "$tmp/list0"
    }
    changed archive "differs from" "printf '!<arch>\ntwo' > lib/libcrypto.a"
    changed header "differs from" "printf other > include/openssl/evp.h"
    changed new-header "differs from" "printf new > include/openssl/new.h"
    changed source "differs from" "sed 's/3\.5\.10/3.5.11/' provider.lock > l; mv l provider.lock"
    changed option "differs from" "sed 's/no-dso/no-xso/' provider.lock > l; mv l provider.lock"
    changed layout "differs from" "echo >> provider.lock"
    changed no-header "lacks include/openssl/ssl.h" "rm include/openssl/ssl.h"
    changed no-archive "lacks lib/libssl.a" "rm lib/libssl.a"
    changed no-lock "lacks ./provider.lock" "rm provider.lock"
    changed dynamic "not a static archive" "printf '\317\372\355\376' > lib/libcrypto.a"
    changed link "not one of its files" "rm lib/libssl.a; ln -s libcrypto.a lib/libssl.a"
    n=0
    for extra in lib/libblst.a lib/libcrypto.dylib bin/openssl include/other.h include/openssl/sub/a.h include/openssl/.a.h include/openssl/a.inc; do
        n=$((n+1))
        changed "extra$n" "not one of its files" "mkdir -p '${extra%/*}'; printf '!<arch>\n' > '$extra'"
    done
}

xcode=/Applications/Xcode.app/Contents/Developer
usr=$xcode/Toolchains/XcodeDefault.xctoolchain/usr
sdk=$xcode/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk

# The recipe digest, made again here from the files and the words that the
# specification fixes.
part_identity() {
    "$program" measure plain 0 > "$tmp/plain.json"
    has() { grep -qF "$1" "$tmp/plain.json" || fail "the plain recipe lacks $1"; }
    member() { sed 's/.*"'"$1"'":{"digest":"\([^"]*\)","version":"\([^"]*\)"}.*/\'"$2"'/' "$tmp/plain.json"; }
    clang=$(digest tool < "$usr/bin/clang")
    ld=$(digest tool < "$usr/bin/ld")
    info=$(digest tool < "$usr/bin/dyld_info")
    same "$clang" "$(member cc 1)" "the compiler"
    same "$ld" "$(member linker 1)" "the linker"
    has "\"inspector\":\"$info\""
    libraries=
    for name in libLTO.dylib libcodedirectory.dylib libswiftDemangle.dylib libtapi.dylib; do
        libraries="$libraries${libraries:+,}\"$name\":\"$(digest tool < "$usr/lib/$name")\""
    done
    has "\"tool_libraries\":{$libraries}"
    for path in usr/include/stdint.h usr/include/dispatch/dispatch.h usr/lib/libSystem.tbd SDKSettings.json; do
        has "\"$sdk/$path\":\"$(digest tool < "$sdk/$path")\""
    done
    compile="--no-default-config -target arm64-apple-macos14.0 -std=c11 -O3 -fwrapv -fno-strict-aliasing -Wall -Wextra -Werror -Wdate-time -Wno-infinite-recursion -fno-stack-check -fno-stack-protector -fno-builtin -fno-modules -fno-autolink -D_FORTIFY_SOURCE=0 -g0 -fdebug-compilation-dir=. -integrated-as -isysroot {sdk} -nostdinc -isystem {resource}/include -isystem {sdk}/usr/include -MD -MF compile.d -c program.c -o program.o"
    link="-arch arm64 -platform_version macos 14.0 {sdk_version} -syslibroot {sdk} -Z -ignore_auto_link -e _main -exported_symbol _main -adhoc_codesign -reproducible -fatal_warnings -dependency_info link.d -o program program.o {sdk}/usr/lib/libSystem.tbd"
    imports="___srget ___stderrp ___stdinp ___stdoutp _bzero _calloc _dispatch_apply_f _exit _ferror _fflush _fgetc _flockfile _fputs _free _funlockfile _fwrite _memcpy _memmove _memset"
    printf '{"compile":%s,"environment":[["LC_ALL","C"],["SOURCE_DATE_EPOCH","0"],["ZERO_AR_DATE","1"]],"id":"cc-macos-arm64/1","imports":%s,"inspect":["-imports","-linked_dylibs","program"],"link":%s,"sdk_root":"Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk","stage":"S0","target":"arm64-apple-macos","tool_libraries":{%s},"toolchain":"Toolchains/XcodeDefault.xctoolchain/usr","tools":[["bin/clang","%s","%s"],["bin/ld","%s","%s"],["bin/dyld_info","%s"],["MacOSX.sdk","%s","%s"]]}' \
        "$(array "$compile")" "$(array "$imports")" "$(array "$link")" "$libraries" \
        "$(member cc 2)" "$clang" "$(member linker 2)" "$ld" "$info" "$(member sdk 2)" "$(member sdk 1)" > "$tmp/record"
    same "$(digest recipe < "$tmp/record")" "$(sed 's/^{"digest":"\([^"]*\)".*/\1/' "$tmp/plain.json")" "the recipe digest"
}

# RECIPE CASE ARTIFACT of the Rust compiler. A release with the runtime
# depends on its C files as well, so files.c is only listed by the tools.
reference() {
    cat <<'EOF'
sha256:50645557fcebf5aa10e60bf11d6d49fba9f128774962750026b13e49c9fcf329 plain sha256:f0699387053251335d00465be0d49d3f0848021ab6196632ccb6e3fbb1ff3b37
EOF
}

# build LABEL KIND NEEDS CASE EXPECTED_OUTPUT
build() {
    "$program" build "$2" "$3" "$tmp/$1" < "$cases/$4.c" > "$tmp/$1.out" || { cat "$tmp/$1.out" >&2; fail "$1 failed"; }
    made=$(sed -n 1p "$tmp/$1.out")
    same "$(digest artifact < "$made")" "$(sed -n 2p "$tmp/$1.out")" "$1: its digest"
    same "$(digest generated-c < "$cases/$4.c")" "$(sed -n 3p "$tmp/$1.out")" "$1: the digest of its C"
    same "$(sed -n '2s/sha256://p' "$tmp/$1.out")" "${made##*program-}" "$1: its name"
    same 1 "$(find "$tmp/$1" -mindepth 1 | grep -c .)" "$1: files left"
    same "$5" "$("$made")" "$1: its output"
}
part_plain() {
    build plain1 plain 0 plain 11 &
    first=$!
    "$program" measure plain 0 > "$tmp/plain2.json"
    build plain2 plain 0 plain 11
    wait "$first"
    cmp "$tmp"/plain1/program-* "$tmp"/plain2/program-*
    own=$(recipe "$tmp/plain2.json")
    known=$(reference | sed -n "s/^$own plain //p")
    if [ -z "$known" ]; then echo "recipe/check.sh: no reference result for recipe $own" >&2; return; fi
    same "$known" "$(sed -n 2p "$tmp/plain1.out")" "the program of the Rust compiler"
}
part_runtime() {
    build release1 release 1 files absent & a=$!
    build release2 release 1 files absent & b=$!
    build checked checked 1 files absent
    wait "$a"
    wait "$b"
    cmp "$tmp"/release1/program-* "$tmp"/release2/program-*
}
# Wide division stays inside the program, so the recipe without a runtime
# builds it. The operands depend on the empty input, so nothing is folded.
part_wide() { build wide plain 0 wide "$(printf '281474976710655\n8\n1')"; }

# Four tasks on four workers, and atomics. Without the runtime no program
# with tasks is linked.
part_tasks() {
    tasks=$(printf '42\n43\n44\n45') atomics=$(printf '41\n42\n1')
    build tasks1 release 1 tasks "$tasks" & a=$!
    build tasks2 release 1 tasks "$tasks" & b=$!
    build tasks3 checked 1 tasks "$tasks"
    build atomics1 release 1 atomics "$atomics" & c=$!
    build atomics2 checked 1 atomics "$atomics"
    for pid in "$a" "$b" "$c"; do wait "$pid"; done
    cmp "$tmp"/tasks1/program-* "$tmp"/tasks2/program-*
    refused closed "$absent_code" "$absent" sh -c '"$1" build plain 0 "$2" < "$3"' sh "$program" "$tmp/closed" "$cases/tasks.c"
}

# A release and a checked program, each from two places. The second ends at a
# failed check, which it names.
part_rebuilt() {
    again() {
        "$program" build plain 0 "$tmp/$1-first" < "$cases/$1.c" > "$tmp/$1-first.out" & a=$!
        "$program" build plain 0 "$tmp/$1 in a different location" < "$cases/$1.c" > "$tmp/$1-other.out" || { cat "$tmp/$1-other.out" >&2; fail "$1 failed"; }
        wait "$a"
        made=$(sed -n 1p "$tmp/$1-other.out")
        cmp "$(sed -n 1p "$tmp/$1-first.out")" "$made"
        same "$(sed -n 2p "$tmp/$1-first.out")" "$(sed -n 2p "$tmp/$1-other.out")" "$1: its digest"
        same "$(digest artifact < "$made")" "$(sed -n 2p "$tmp/$1-other.out")" "$1: its digest"
        status=0
        "$made" > "$tmp/$1.said" 2> "$tmp/$1.err" || status=$?
        same "$2" "$status" "$1: its status"
        printf -- "$3" | cmp - "$tmp/$1.said"
        printf -- "$4" | cmp - "$tmp/$1.err"
    }
    again console 0 '-9223372036854775808\n-1\n0\n9223372036854775807\n0\n1\n18446744073709551615\nfalsetrue\0007"\\%%\r\303\251\377\0009' ''
    again bounds 101 before 'main::main#s2.bounds.1 <generated>\n'
    # From tests of the Rust recipe for Linux.
    again bounded 7 'bounded image\n' ''
}

# The program of a test suite runs the case whose number is its only
# argument.
part_selectors() {
    "$program" build plain 0 "$tmp/suite" < "$cases/selectors.c" > "$tmp/suite.out" || { cat "$tmp/suite.out" >&2; fail "the suite failed"; }
    suite=$(sed -n 1p "$tmp/suite.out")
    chosen() {
        status=0
        "$suite" "$1" > "$tmp/suite.said" 2> "$tmp/suite.err" || status=$?
        same "$2" "$status" "the status of case $1"
        same "$3" "$(cat "$tmp/suite.said")" "the output of case $1"
        [ ! -s "$tmp/suite.err" ] || fail "case $1 wrote an error"
    }
    chosen 0 0 one
    chosen 1 0 two
    chosen 2 2 ""
    chosen bad 2 ""
}

# A program has only the listed functions of the C library, also where a
# release links all of it.
part_libc() {
    denied() {
        printf '%s\n' "$2" > "$tmp/libc-$1.c"
        refused "libc-$1" C0713 "$outside" sh -c '"$1" build plain 0 "$2" < "$3"' sh "$program" "$tmp/libc" "$tmp/libc-$1.c"
    }
    mkdir "$tmp/libc"
    denied system '#include <stdlib.h>
int main(void) { return system("true"); }'
    denied fopen '#include <stdio.h>
int main(void) { return fopen("unexpected", "r") == 0; }'
    echo 'int main(void) { return; }' > "$tmp/libc-none.c"
    refused libc-none C0712 "$invalid" sh -c '"$1" build plain 0 "$2" < "$3"' sh "$program" "$tmp/libc" "$tmp/libc-none.c"
    same "" "$(find "$tmp/libc" -mindepth 1)" "files left by refused builds"
    printf '#include <stdio.h>\nint main(void) { return fputs("hello", stdout) < 0; }\n' | "$program" build plain 0 "$tmp/libc" > "$tmp/libc.out" || { cat "$tmp/libc.out" >&2; fail "fputs was refused"; }
    same hello "$("$(sed -n 1p "$tmp/libc.out")")" "the output"
}

# The runtime opens a directory only when no link stands at its end. The
# numbers in the case are those of Linux.
part_directory() {
    source=$tmp/directory.c
    if [ "$system" = Darwin ]; then sed 's/ELOOP = 40/ELOOP = 62/' "$cases/directory.c" > "$source"; else cp "$cases/directory.c" "$source"; fi
    "$program" measure plain 0 > "$tmp/alone.json" & a=$!
    "$program" measure release 1 > "$tmp/served.json"
    wait "$a"
    one=$(recipe "$tmp/alone.json") two=$(recipe "$tmp/served.json")
    same 71,71 "${#one},${#two}" "the lengths of two recipe digests"
    [ "$one" != "$two" ] || fail "the runtime does not change the recipe"
    id=$(sed -n '1s/.*"id":"\(cc-[^"]*\)\/1".*/\1/p' "$tmp/alone.json")
    grep -qF "\"id\":\"$id/2\"" "$tmp/served.json" || fail "the recipe with the runtime is not $id/2"
    refused unserved "$absent_code" "$absent" sh -c '"$1" build plain 0 "$2" < "$3"' sh "$program" "$tmp/unserved" "$source"
    "$program" build release 1 "$tmp/served1" < "$source" > "$tmp/served1.out" & a=$!
    "$program" build release 1 "$tmp/served2" < "$source" > "$tmp/served2.out" || { cat "$tmp/served2.out" >&2; fail "the build failed"; }
    wait "$a"
    made=$(sed -n 1p "$tmp/served1.out")
    other=$(sed -n 1p "$tmp/served2.out")
    cmp "$made" "$other"
    same "$(digest artifact < "$made")" "$(sed -n 2p "$tmp/served1.out")" "its digest"
    mkdir "$tmp/folder"
    ln -s "$tmp/folder" "$tmp/folder-link"
    status=0
    "$made" "$tmp/folder" "$tmp/folder-link" "$other" || status=$?
    same 0 "$status" "the status of the directory program"
}

# The Windows recipes make the same program twice, link none that calls
# another function, and leave nothing behind then.
part_windows_images() {
    cat > "$tmp/image.c" <<'EOF'
#include <stdio.h>
#include <stdint.h>
int main(void) { volatile uint8_t scratch[8192];
for (size_t i = 0; i < sizeof scratch; ++i) scratch[i] = (uint8_t)i;
return scratch[8191] != 255 || fwrite("hello", 1, 5, stdout) != 5; }
EOF
    printf 'extern int system(const char *);\nint main(void) { return system("true"); }\n' > "$tmp/image-denied.c"
    echo 'int main(void) { return; }' > "$tmp/image-none.c"
    for target in 3 4; do
        mkdir "$tmp/image$target"
        refused "image-denied$target" C0713 "generated COFF object references an unsupported external symbol" \
            sh -c '"$1" windows 0 "$2" "$3" < "$4"' sh "$program" "$target" "$tmp/image$target" "$tmp/image-denied.c"
        refused "image-none$target" C0712 "Clang did not produce the selected Windows COFF object" \
            sh -c '"$1" windows 0 "$2" "$3" < "$4"' sh "$program" "$target" "$tmp/image$target" "$tmp/image-none.c"
        same "" "$(find "$tmp/image$target" -mindepth 1)" "files left by a refused build"
        case $target in 3) machine=64aa ;; 4) machine=6486 ;; esac
        for one in "$cases/selectors.c" "$tmp/image.c"; do
            twice "$(basename "$one" .c)$target" 0 "$target" "$one"
            # The header of the image is at the offset that byte 60 gives.
            header=$(od -An -tu4 -j60 -N4 "$made" | tr -d ' ')
            same "50450000$machine" "$(od -An -v -tx1 -j"$header" -N6 "$made" | tr -d ' \n')" "the signature and processor"
        done
        [ "$system" != Windows ] || [ "$target" != "$(windows_target)" ] || same hello "$("$made")" "the output"
    done
}
# twice LABEL NEEDS TARGET FILE.c : two equal programs, one of them $made
twice() {
    "$program" windows "$2" "$3" "$tmp/$1-one" < "$4" > "$tmp/$1-one.out" & a=$!
    "$program" windows "$2" "$3" "$tmp/$1-two" < "$4" > "$tmp/$1-two.out" || { cat "$tmp/$1-two.out" >&2; fail "$1 failed"; }
    wait "$a"
    made=$(sed -n 1p "$tmp/$1-one.out")
    cmp "$made" "$(sed -n 1p "$tmp/$1-two.out")"
    same "$(sed -n 2p "$tmp/$1-one.out")" "$(sed -n 2p "$tmp/$1-two.out")" "$1: its digest"
    same "$(digest artifact < "$made")" "$(sed -n 2p "$tmp/$1-one.out")" "$1: its digest"
}
# The number of the Windows target that runs this.
windows_target() { if "$program" measure plain 0 | grep -qF '"target":"aarch64-'; then echo 3; else echo 4; fi; }

# The client of the services in C, which has macros, so it goes to the tools
# as it is. It tests tasks, files, the environment and TCP.
part_windows_services() {
    runtime=crates/makoto-cgen/tests/runtime
    { cat crates/makoto-cgen/src/rt_abi.h; printf '\nstatic int tcp_test(void);\n'; cat "$runtime/windows-services.c"; echo; cat "$runtime/windows-net.h"; echo; } > "$tmp/client.c"
    printf 'extern int CreateThread(void); int main(void) {return CreateThread();}\n' > "$tmp/direct.c"
    targets="3 4"
    if [ "$system" = Windows ]; then targets=$(windows_target); else echo "recipe/check.sh: the programs with services are built and not started here" >&2; fi
    for target in $targets; do
        "$program" windows 0 "$target" > "$tmp/image-alone$target"
        "$program" windows 1 "$target" > "$tmp/image-served$target"
        [ "$(recipe "$tmp/image-alone$target")" != "$(recipe "$tmp/image-served$target")" ] || fail "the services do not change the recipe"
        "$program" screen < "$tmp/direct.c"
        refused "direct$target" C0713 "generated COFF object references an unsupported external symbol" \
            sh -c '"$1" windows 1 "$2" "$3" < "$4"' sh "$program" "$target" "$tmp/direct$target" "$tmp/direct.c"
        twice "client$target" 1 "$target" "$tmp/client.c"
        if [ "$system" = Windows ]; then (cd "$tmp" && TRIAL=value "$made" "two args") || fail "the client failed"; fi
        # Four tasks that count with one lock and one atomic number.
        for mode in checked release; do
            twice "contention-$mode$target" 1 "$target" "$cases/contention-$mode.c"
            if [ "$system" = Windows ]; then same "$(printf '4000\n4000')" "$("$made")" "the four tasks, $mode"; fi
        done
    done
}

# An installation of Xcode behind a link is used under the name of the link,
# and is the same recipe. The program from the placed copies looks for Xcode
# below its own directory.
part_xcode_link() {
    mkdir -p "$standins/Applications"
    rm -f "$standins/Applications/Xcode.app"
    ln -s /Applications/Xcode.app "$standins/Applications/Xcode.app"
    "$program" measure plain 0 > "$tmp/direct.json" & a=$!
    "$placed" measure plain 0 > "$tmp/linked.json" || { cat "$tmp/linked.json" >&2; fail "the linked Xcode was refused"; }
    wait "$a"
    grep -qF "\"resource\":\"$standins/Applications/Xcode.app/" "$tmp/linked.json" || fail "the compiler's directory lost the name of the link"
    sed "s#$standins/Applications/#/Applications/#g" "$tmp/linked.json" | cmp - "$tmp/direct.json"
    "$program" build plain 0 "$tmp/direct" < "$cases/plain.c" > "$tmp/direct.out" & a=$!
    "$placed" build plain 0 "$tmp/linked" < "$cases/plain.c" > "$tmp/linked.out" || { cat "$tmp/linked.out" >&2; fail "the build with the linked Xcode failed"; }
    wait "$a"
    cmp "$(sed -n 1p "$tmp/direct.out")" "$(sed -n 1p "$tmp/linked.out")"
    rm -f "$standins/Applications/Xcode.app"
}

# Copies, moves and zeroing that the compiler may turn into calls. Neither
# the place nor an earlier or a refused build changes the program.
part_signed() {
    left=$tmp/left
    right="$tmp/right directory with spaces"
    "$program" build plain 0 "$left" < "$cases/copies.c" > "$tmp/left.out" & a=$!
    "$program" build plain 0 "$right" < "$cases/copies.c" > "$tmp/right.out"
    wait "$a"
    made=$(sed -n 1p "$tmp/left.out")
    cmp "$made" "$(sed -n 1p "$tmp/right.out")"
    for path in "$left" "$right"; do if grep -qaF "$path" "$made"; then fail "the program holds the path $path"; fi; done
    status=0
    "$made" > "$tmp/copies.out" 2> "$tmp/copies.err" || status=$?
    same 37 "$status" "the exit status"
    same 4d00 "$(od -An -v -tx1 "$tmp/copies.out" | tr -d ' \n')" "the output"
    [ ! -s "$tmp/copies.err" ] || fail "the program wrote an error"
    /usr/bin/codesign -dv --verbose=2 "$made" 2>&1 | grep -xF "Signature=adhoc" > "$tmp/signature" || fail "the program has no ad-hoc signature"
    before=$(sha < "$made")
    into() { printf '%s\n' "$4" > "$tmp/$1.c"; refused "$1" "$2" "$3" sh -c '"$1" build plain 0 "$2" < "$3"' sh "$program" "$left" "$tmp/$1.c"; }
    into getpid C0713 "native artifact imports disallowed symbol _getpid" 'extern int getpid(void); int main(void) {return getpid();}'
    into error C0712 "unsupported compiler input in generated C" '#error invalid'
    into text C0712 "Apple clang did not compile the generated C" 'invalid C'
    same "$before" "$(sha < "$made")" "the earlier program"
    same 1 "$(find "$left" -mindepth 1 | grep -c .)" "files left"
    # The frame of 64 KiB has no probe in a closed build, and one where the
    # program can run on the stack of a task.
    "$program" build checked 1 "$tmp/probed" < "$cases/copies.c" > "$tmp/probed.out"
    probe() { "$usr/bin/otool" -tV "$1" | sed -n '/^_main:/,/^_/p' | grep -c ___chkstk_darwin || :; }
    same 0 "$(probe "$made")" "stack probes of a closed build"
    [ "$(probe "$(sed -n 1p "$tmp/probed.out")")" -gt 0 ] || fail "the checked build has no stack probe"
}

# What each unit of the runtime reads of the SDK.
part_headers() {
    "$program" measure release 1 > "$tmp/headers1" & a=$!
    "$program" measure release 1 > "$tmp/headers2"
    wait "$a"
    cmp "$tmp/headers1" "$tmp/headers2"
    refused blst C0712 "found in none of: $tmp/no-blst" env MAKOTO_BLST_PREFIX="$tmp/no-blst" "$program" measure checked 9
    unit() { sed -n 's/.*"'"$1"'":{"files":{[^}]*},"logical":{\([^}]*\)},"staged":{}}.*/\1/p' "$tmp/headers1" | sed 1q | tr , '\n' | sed 's/^"\([^"]*\)":.*/\1/'; }
    for name in host.c host_net.c rt_sched.c rt_switch_arm64.S; do
        unit "$name" > "$tmp/unit-$name"
        grep -q . "$tmp/unit-$name" || fail "$name has no inventory"
        same "" "$(grep -v '^sdk/\|^resource/' "$tmp/unit-$name" || :)" "what $name reads elsewhere"
    done
    reads() { grep -qxF "sdk/usr/include/$2" "$tmp/unit-$1" || fail "the inventory of $1 lacks $2"; }
    for name in dirent.h stdio.h sys/stat.h; do reads host.c "$name"; done
    for name in sys/socket.h netdb.h stdio.h; do reads host_net.c "$name"; done
    same sdk/SDKSettings.json "$(cat "$tmp/unit-rt_switch_arm64.S")" "the inventory of the context switch"
    # Two properties of the compiler that an inventory relies on: a header
    # that is only looked for is reported, and no assembler text can read a
    # file unseen, while a label is allowed.
    cc() { "$usr/bin/clang" --no-default-config -target arm64-apple-macos14.0 -std=c11 -isysroot "$sdk" -fno-gnu-inline-asm "$@"; }
    printf '#if __has_include(<fnmatch.h>)\nint found;\n#endif\n' > "$tmp/probe.c"
    cc -M -MT program.o "$tmp/probe.c" > "$tmp/probe.d"
    grep -qF "$sdk/usr/include/fnmatch.h" "$tmp/probe.d" || fail "a header that is looked for is not reported"
    printf 'extern int renamed(void) __asm("_other");\n' > "$tmp/label.c"
    cc -c "$tmp/label.c" -o "$tmp/label.o"
    printf '__asm__(".incbin \\"/etc/hosts\\"");\n' > "$tmp/asm.c"
    if cc -c "$tmp/asm.c" -o "$tmp/asm.o" 2> "$tmp/asm.err"; then fail "inline assembly was compiled"; fi
    grep -qF "inline assembly is disabled" "$tmp/asm.err" || fail "another refusal of inline assembly"
}

# A checked build measures an archive by its bytes, whatever is in it.
# MAKOTO_BLST_PREFIX names one with stand-ins for the functions of blst, so
# only OpenSSL must be installed.
part_archives() {
    if [ ! -f /opt/homebrew/opt/openssl@3/lib/libcrypto.a ]; then echo "recipe/check.sh: no installed OpenSSL, so checked links with an archive were not checked" >&2; return; fi
    printf 'extern int next(int);\nint main(int argc, char **argv) { (void)argv; return next(argc) - 2; }\n' > "$tmp/next.c"
    # archive NAME NEXT OPTION...
    archive() {
        own=$tmp/blst-$1 body=$2
        shift 2
        mkdir -p "$own/include" "$own/lib"
        cat > "$own/include/blst.h" <<'EOF'
#include <stddef.h>
#include <stdint.h>
typedef struct { uint8_t b[32]; } blst_scalar;
typedef struct { uint64_t l[36]; } blst_p2;
void blst_scalar_from_lendian(blst_scalar *out, const uint8_t in[32]);
_Bool blst_sk_check(const blst_scalar *a);
void blst_hash_to_g2(blst_p2 *out, const uint8_t *msg, size_t n, const uint8_t *dst, size_t m, const uint8_t *aug, size_t k);
void blst_sign_pk_in_g1(blst_p2 *out, const blst_p2 *hash, const blst_scalar *sk);
void blst_p2_compress(uint8_t out[96], const blst_p2 *in);
EOF
        echo '/* nothing */' > "$own/include/blst_aux.h"
        cat > "$own/blst.c" <<'EOF'
#include "include/blst.h"
void blst_scalar_from_lendian(blst_scalar *out, const uint8_t in[32]) { out->b[0] = in[0]; }
_Bool blst_sk_check(const blst_scalar *a) { return a->b[0] != 0; }
void blst_hash_to_g2(blst_p2 *out, const uint8_t *msg, size_t n, const uint8_t *dst, size_t m, const uint8_t *aug, size_t k) { (void)msg; (void)dst; (void)aug; out->l[0] = n + m + k; }
void blst_sign_pk_in_g1(blst_p2 *out, const blst_p2 *hash, const blst_scalar *sk) { out->l[0] = hash->l[0] + sk->b[0]; }
void blst_p2_compress(uint8_t out[96], const blst_p2 *in) { out[0] = (uint8_t)in->l[0]; }
EOF
        printf '%s\n' "$body" >> "$own/blst.c"
        (cd "$own" && "$usr/bin/clang" --no-default-config -target arm64-apple-macos14.0 -isysroot "$sdk" "$@" blst.c)
        [ -f "$own/lib/libblst.a" ] || (cd "$own" && ZERO_AR_DATE=1 "$usr/bin/libtool" -static -o lib/libblst.a blst.o)
        rm -f "$own"/blst.*
    }
    link() { MAKOTO_BLST_PREFIX="$tmp/blst-$1" "$program" build checked 13 "$tmp/$2" < "$tmp/next.c"; }
    one='int next(int n) { return n + 1; }'
    archive debug "$one" -g -c
    archive dynamic "$one" -dynamiclib -install_name /nonexistent/libnext.dylib -o lib/libblst.a
    archive available 'int next(int n) { if (__builtin_available(macOS 99.0, *)) { return n; } return n + 1; }' -c
    archive division 'int next(int n) { unsigned __int128 a = (unsigned __int128)n << 70; return (int)(a / (a + (unsigned)n)) + 2; }' -c
    # An object with debug information would name its own path in the program.
    link debug debug1 > "$tmp/debug1.out" & a=$!
    link debug debug2 > "$tmp/debug2.out"
    wait "$a"
    made=$(sed -n 1p "$tmp/debug1.out")
    cmp "$made" "$(sed -n 1p "$tmp/debug2.out")"
    "$made" || fail "the program with an archive failed"
    if grep -qaF .makoto-stage- "$made"; then fail "the program names its stage"; fi
    # A dynamic library under the name of an archive would be loaded.
    refused dynamic C0713 "links a dynamic library other than libSystem" link dynamic dynamic
    # The linker reads no archive of the compiler: what only that defines is
    # missing, and what libSystem has comes from there.
    refused available C0712 "could not link checked native host program" link available available
    grep -qF ___isPlatformVersionAtLeast "$tmp/available.refused" || fail "another function was missing"
    link division division > "$tmp/division.out"
    "$(sed -n 1p "$tmp/division.out")" || fail "the program with a wide division failed"
    "$usr/bin/dyld_info" -imports "$(sed -n 1p "$tmp/division.out")" > "$tmp/division.imports"
    grep -q '___udivti3 *(from libSystem)' "$tmp/division.imports" || fail "the division is not of libSystem"
    same "" "$(find "$tmp/dynamic" "$tmp/available" -mindepth 1 2> /dev/null)" "files left by refused links"
}
part_address() { build address address 1 files absent; }
part_thread() { build thread thread 1 files absent; }

# A failed step names its reason and leaves nothing behind.
part_refusals() {
    mkdir "$tmp/none"
    bad() {
        label=$1 code=$2 words=$3
        printf '%s\n' "$4" > "$tmp/$label.c"
        refused "$label" "$code" "$words" sh -c '"$1" build plain 0 "$2" < "$3"' sh "$program" "$tmp/none" "$tmp/$label.c"
    }
    bad syntax C0712 "Apple clang did not compile the generated C" 'int main(void) { return x; }' & a=$!
    bad warning C0712 "Apple clang did not compile the generated C" 'int main(void) { int unused; return 0; }' & b=$!
    bad undefined C0712 "Apple ld did not link the generated object" 'int mk_absent(void); int main(void) { return mk_absent(); }' & c=$!
    bad import C0713 "native artifact imports disallowed symbol _system" 'int system(const char *); int main(void) { return system("true"); }' & d=$!
    bad directive C0712 "unsupported compiler input in generated C" '#define main other'
    for pid in "$a" "$b" "$c" "$d"; do wait "$pid"; done
    same "" "$(find "$tmp/none" -mindepth 1)" "files left by refused builds"
    printf file > "$tmp/file"
    refused occupied C0711 "" sh -c '"$1" build plain 0 "$2" < "$3"' sh "$program" "$tmp/file" "$cases/plain.c"
    same file "$(cat "$tmp/file")" "the file at the output path"
}

# A release links only a listed provider. An installed OpenSSL with a
# correct lock is real enough for the header inventory and is not listed.
part_release_provider() {
    absent() { refused "$1" C0721 "TLS and cryptography need a static OpenSSL here" env MAKOTO_UNIX_CRYPTO="$2" "$program" measure release "$3"; }
    refused unset C0721 "TLS and cryptography need a static OpenSSL here" env -u MAKOTO_UNIX_CRYPTO "$program" measure release 3
    absent empty "" 3
    absent relative "providers/0" 5
    # This one exists, so only its form is wrong.
    absent within "toolchain" 5
    absent missing "$tmp/missing-provider" 7
    find_installed
    if [ -z "$installed" ]; then echo "recipe/check.sh: no installed OpenSSL, so its refusal as a provider was not checked" >&2; return; fi
    own=$tmp/installed-provider
    mkdir -p "$own/include/openssl" "$own/lib"
    cp "$installed"/include/openssl/*.h "$own/include/openssl/"
    cp "$installed/lib/libcrypto.a" "$installed/lib/libssl.a" "$own/lib/"
    chmod -R u+w "$own"
    # The lock differs at first. Its own list of files completes it.
    relock_all "$own" arm64-apple-macos
    refused installed C0712 "is not one this compiler names for releases" env MAKOTO_UNIX_CRYPTO="$own" "$program" measure release 3
}
find_installed() {
    installed=
    for path in /opt/homebrew/opt/openssl@3 /usr/local/opt/openssl@3; do if [ -f "$path/lib/libssl.a" ]; then installed=$path; fi; done
}
relock_all() {
    relock "$1" "$2"
    files=$(cd "$1" && find include lib -type f | sort | while read -r path; do printf '"%s":"%s"\n' "$path" "$(digest tool < "$path")"; done | paste -s -d, -)
    rest=$(sed 's/^{"files":{[^}]*},//' "$1/provider.lock")
    printf '{"files":{%s},%s' "$files" "$rest" > "$1/provider.lock"
}

# What is measured before a provider is named for releases, with a program of
# its own. That program alone takes the provider of the environment for a
# qualified one. Without MAKOTO_UNIX_CRYPTO only stand-ins are measured: the
# headers of an installed OpenSSL with archives of empty functions, of which
# one imports what macos-provider-imports.txt names.
part_provider_measure() {
    measuring=$(dirname "$tests")/provider-measure
    [ -x "$measuring" ] || fail "there is no provider-measure beside the module tests"
    users() { ls toolchain/*/*.mkt | grep -v '_test\.mkt$' | xargs grep -l "$1" | paste -s -d ' ' -; }
    same "toolchain/recipe/main.mkt toolchain/recipe/rc_provider_measure.mkt" "$(users 'rc_provider::measure_at(')" "the modules that choose a list of providers"
    same toolchain/recipe/rc_provider_measure.mkt "$(users 'rc_macos::provider_imports(')" "the modules that read refused imports"
    same "toolchain/recipe/check.sh" "$(grep -l rc_provider_measure toolchain/*.sh toolchain/*/*.sh | paste -s -d ' ' -)" "the scripts that build provider-measure"

    # The runtime's functions as the compiler reads them, and a header with
    # one less, one more and two that only comments have.
    header=crates/makoto-cgen/src/rt_abi.h
    "${CC:-cc}" -E -P "$header" | tr '\n' ' ' | grep -o 'mk_[a-z0-9_]* *(' | tr -d ' (' | sort | grep -vx mk_os_bls_sign > "$tmp/declared"
    "$measuring" functions < "$header" | sort > "$tmp/functions"
    cmp "$tmp/declared" "$tmp/functions"
    { grep -v '^void mk_rt_yield(' "$header"; printf 'int64_t mk_os_more(void);\n/* void mk_os_less(void); */\n * int64_t mk_os_none(void);\n'; } > "$tmp/other.h"
    { grep -vx mk_rt_yield "$tmp/declared"; echo mk_os_more; } | sort > "$tmp/declared-other"
    "$measuring" functions < "$tmp/other.h" | sort | cmp "$tmp/declared-other" -

    find_installed
    if [ "$system" != Darwin ] || [ -z "$installed" ]; then echo "recipe/check.sh: no stand-in archives here, so the comparison with macos-provider-imports.txt was not checked" >&2
    else
        grep '^_' crates/makoto-cgen/src/recipe/macos-provider-imports.txt > "$tmp/listed"
        stubs() {
            own=$tmp/stubs-$1
            mkdir -p "$own/include/openssl" "$own/lib"
            cp "$installed"/include/openssl/*.h "$own/include/openssl/"
            chmod -R u+w "$own"
            for library in crypto ssl; do
                { sed 's/.*/extern void i&(void) __asm__("&");/' "$2"
                  printf 'static void (*const volatile used[])(void) = {%s};\n' "$(sed 's/^/i/' "$2" | paste -s -d, -)"
                  "$usr/bin/nm" -gUj "$installed/lib/lib$library.a" | grep '^_[A-Za-z0-9_]*$' | sort -u |
                      sed 's/.*/void s&(void) __asm__("&"); void s&(void) { (void)used[0]; }/'
                } > "$own.c"
                "$usr/bin/clang" --no-default-config -target arm64-apple-macos14.0 -isysroot "$sdk" -std=c11 -O1 -c "$own.c" -o "$own.o"
                "$usr/bin/ar" rcs "$own/lib/lib$library.a" "$own.o"
            done
            relock_all "$own" arm64-apple-macos
        }
        stubs exact "$tmp/listed" & a=$!
        sed '$d' "$tmp/listed" > "$tmp/listed-less"
        stubs less "$tmp/listed-less" & b=$!
        { cat "$tmp/listed"; echo _system; } | sort > "$tmp/listed-more"
        stubs more "$tmp/listed-more"
        wait "$a"
        wait "$b"
        with() { env MAKOTO_UNIX_CRYPTO="$tmp/stubs-$1" "$measuring" "$2"; }
        with exact imports > "$tmp/imports" || { cat "$tmp/imports"; fail "the imports of the stand-in were refused"; }
        { printf 'provider %s\n' "$(digest tool < "$tmp/stubs-exact/provider.lock")"; cat "$tmp/listed"; } | cmp - "$tmp/imports"
        words="macos-provider-imports.txt must hold exactly the names above"
        refused less C0713 "$words" with less imports
        same "$(cat "$tmp/listed-less")" "$(grep '^_' "$tmp/less.refused")" "the imports with one less"
        refused more C0713 "$words" with more imports
        same "$(cat "$tmp/listed-more")" "$(grep '^_' "$tmp/more.refused")" "the imports with one more"
        grep -qF "error[C0713]: native artifact imports disallowed symbol _system" "$tmp/more.refused" || fail "the link accepted another import"
        with exact rebuild > "$tmp/rebuilt" || { cat "$tmp/rebuilt"; fail "the two releases with the stand-in"; }
        grep -qx '[0-9]* bytes, artifact sha256:[0-9a-f]*' "$tmp/rebuilt" || fail "no digest of the two releases"
        refused again C0713 "native artifact imports disallowed symbol _system" with more rebuild
        # The same directory is no provider for a release of native-recipe.
        refused shipped C0712 "is not one this compiler names for releases" env MAKOTO_UNIX_CRYPTO="$tmp/stubs-exact" "$program" measure release 7
        refused nameless C0721 "MAKOTO_UNIX_CRYPTO names no provider" env -u MAKOTO_UNIX_CRYPTO "$measuring" imports
    fi

    if [ -z "${MAKOTO_UNIX_CRYPTO:-}" ]; then echo "recipe/check.sh: MAKOTO_UNIX_CRYPTO names no provider, so its imports were not measured and no program was released with it" >&2; return; fi
    if [ "$system" = Darwin ]; then "$measuring" imports || fail "the imports of $MAKOTO_UNIX_CRYPTO"; fi
    "$measuring" rebuild || fail "the two releases with $MAKOTO_UNIX_CRYPTO"
}

parts="units screen windows_lists"
if [ "$system" = Windows ]; then parts="$parts selectors windows_images windows_services"; else parts="$parts provider"; fi
if [ "$system-$(uname -m)" = Darwin-arm64 ] && [ -x "$usr/bin/clang" ]; then
    parts="$parts identity plain wide rebuilt selectors libc runtime tasks directory signed headers archives address thread refusals release_provider provider_measure xcode_link"
else echo "recipe/check.sh: no macOS recipe on this host" >&2; fi
[ "$#" -eq 0 ] || parts=$*
standins=$(cat "$tests.root")
placed=$(dirname "$tests")/placed-recipe
env -u MAKOTO_BLST_PREFIX MAKOTO_UNIX_CRYPTO="$standins/unix-crypto" "$tests"
for part in $parts; do
    ( set -eu; "part_$part" ) > "$tmp/$part.log" 2>&1 &
    echo "$part $!" >> "$tmp/pids"
done
bad=0
while read -r part pid; do
    if wait "$pid"; then sed 's/^/  /' "$tmp/$part.log"; else echo "recipe/check.sh: $part failed" >&2; cat "$tmp/$part.log" >&2; bad=1; fi
done < "$tmp/pids"
[ "$bad" -eq 0 ] || exit 1
echo "recipe/check.sh: passed ($parts)"
