#!/bin/sh
# Check the native recipes.
#   check.sh [COMPILER]              (default target/toolchain/makoto-seed)
#   check.sh --built PROGRAM TESTS [PART ...]
#                                    with programs that were built before
#
# The unit, screen and provider cases run on every host. Identities and
# builds need macOS with Xcode in /Applications. cases/plain.c and
# cases/files.c are C that the Rust compiler of revision 48cecfbf wrote, and
# the digests in reference() are of the programs it built from them. They
# hold for one version of the Apple tools, which the recipe digest names.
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

if [ "${1:-}" = --built ]; then
    program=$2
    tests=$3
    shift 3
else
    compiler=${1:-target/toolchain/makoto-seed}
    [ "$#" -eq 0 ] || shift
    program=$tmp/native-recipe
    tests=$tmp/tests
    modules=toolchain/base/diag
    for name in number json text names value toml digest semver codes schema report manifest files sources policy lock; do
        modules="$modules toolchain/certify/cert_$name"
    done
    modules="$modules toolchain/sources/src_toml toolchain/sources/src_object toolchain/cgen/cg_text toolchain/cgen/cg_files"
    for name in target archive base screen units host provider macos elf linux pe win_services win_provider win_tools windows native kept archive_test elf_test pe_test windows_test; do
        modules="$modules toolchain/recipe/rc_$name"
    done
    sh toolchain/recipe/archive.sh "$tmp/archive" toolchain/recipe/main.mkt
    # The module names have no spaces.
    sh toolchain/build-tool.sh "$compiler" toolchain/recipe/main.mkt "$program" --tests "$tests" --embed "$tmp/archive" \
        --std "bytes little_endian path fs directory file_args decimal sha256 byte_index hex utf8 unicode git_tree file_snapshot file_buffer binary64 json byte_writer float_shortest" \
        -- $modules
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

# C that a build accepts from its caller. `printf` spells each case.
part_screen() {
    for name in plain files; do "$program" screen < "$cases/$name.c" || fail "$name.c was refused"; done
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
    recipe=$(sed 's/^{"digest":"\([^"]*\)".*/\1/' "$tmp/plain2.json")
    known=$(reference | sed -n "s/^$recipe plain //p")
    if [ -z "$known" ]; then echo "recipe/check.sh: no reference result for recipe $recipe" >&2; return; fi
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
    absent missing "$tmp/missing-provider" 7
    installed=
    for path in /opt/homebrew/opt/openssl@3 /usr/local/opt/openssl@3; do if [ -f "$path/lib/libssl.a" ]; then installed=$path; fi; done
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
relock_all() {
    relock "$1" "$2"
    files=$(cd "$1" && find include lib -type f | sort | while read -r path; do printf '"%s":"%s"\n' "$path" "$(digest tool < "$path")"; done | paste -s -d, -)
    rest=$(sed 's/^{"files":{[^}]*},//' "$1/provider.lock")
    printf '{"files":{%s},%s' "$files" "$rest" > "$1/provider.lock"
}

parts="units screen provider"
if [ "$(uname -s)-$(uname -m)" = Darwin-arm64 ] && [ -x "$usr/bin/clang" ]; then
    parts="$parts identity plain runtime address thread refusals release_provider"
else echo "recipe/check.sh: no macOS recipe on this host" >&2; fi
[ "$#" -eq 0 ] || parts=$*
"$tests"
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
