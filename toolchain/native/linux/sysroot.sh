#!/bin/sh
# Collect the tools and libraries that make executables for Linux on ARM64.
#   sh sysroot.sh debian OUTPUT            on Debian or Ubuntu, from the
#       packages clang, lld, llvm, musl-dev and libclang-rt-dev
#   sh sysroot.sh zig LLVM LLD WORK OUTPUT     from the musl that comes with
#       Zig, on any host. LLVM and LLD are the directories of those tools,
#       and Zig keeps its files in WORK.
# OUTPUT gets bin/ with links to Clang, LLD and llvm-readelf, clang/ with
# the headers of Clang, include/ and lib/ of musl, and the file order with
# the order of a link. The line objects stands for the program. Nothing is
# downloaded.
set -eu
usage() { sed -n '2,12s/^# \{0,1\}//p' "$0" >&2; exit 2; }
[ "$#" -ge 2 ] || usage
fail() { echo "sysroot.sh: $*" >&2; exit 1; }

# take DIRECTORY FILE [NAME]
take() { [ -f "$1/$2" ] || fail "no $1/$2"; cp "$1/$2" "$output/lib/${3:-$2}"; }

tools() {
    ln -sf "$1/clang" "$output/bin/clang"
    ln -sf "$2/ld.lld" "$output/bin/ld.lld"
    ln -sf "$1/llvm-readelf" "$output/bin/llvm-readelf"
    for tool in clang ld.lld llvm-readelf; do [ -x "$output/bin/$tool" ] || fail "no $tool"; done
    ln -sfn "$("$1/clang" -print-resource-dir)/include" "$output/clang"
}

start() {
    [ ! -e "$output" ] || fail "$output exists already"
    mkdir -p "$output/bin" "$output/lib" "$output/include"
}

case $1 in
    debian)
        [ "$#" -eq 2 ] || usage
        output=$2
        start
        llvm=$(dirname "$(readlink -f /usr/bin/clang)")
        tools "$llvm" "$(dirname "$(readlink -f /usr/bin/ld.lld)")"
        cp -R /usr/include/aarch64-linux-musl/. "$output/include/"
        for name in crt1.o crti.o crtn.o libc.a; do take /usr/lib/aarch64-linux-musl "$name"; done
        take "$("$llvm/clang" -print-resource-dir)/lib/linux" libclang_rt.builtins-aarch64.a builtins.a
        printf '%s\n' crt1.o crti.o objects libc.a builtins.a crtn.o > "$output/order" ;;
    zig)
        [ "$#" -eq 5 ] || usage
        output=$5
        start
        tools "$2" "$3"
        mkdir -p "$4"
        work=$(CDPATH='' cd "$4" && pwd -P)
        # Zig compiles musl for the first program that it links. The link
        # then names every file.
        echo 'int main(void) { return 0; }' > "$work/empty.c"
        ZIG_LOCAL_CACHE_DIR=$work/local ZIG_GLOBAL_CACHE_DIR=$work/global \
            zig cc -target aarch64-linux-musl -static -v "$work/empty.c" -o "$work/empty" 2> "$work/log" || { tail -5 "$work/log" >&2; fail 'zig failed'; }
        sed -n 's/^ld\.lld .*--entry _start/&/p' "$work/log" | tail -1 | tr ' ' '\n' > "$work/link"
        for name in crt1.o libc.a libzigc.a libcompiler_rt.a; do
            from=$(grep "/$name\$" "$work/link" | head -1)
            [ -n "$from" ] || fail "zig links no $name"
            take "$(dirname "$from")" "$name"
        done
        mv "$output/lib/libcompiler_rt.a" "$output/lib/builtins.a"
        # Zig searches the second directory first.
        headers=$(zig env | sed -n 's/^ *[."]*lib_dir["]* *[=:] *"\(.*\)".*/\1/p')/libc/include
        [ -d "$headers/generic-musl" ] || fail "no headers in $headers"
        for name in generic-musl aarch64-linux-musl; do cp -Rf "$headers/$name/." "$output/include/"; done
        printf '%s\n' crt1.o objects libc.a libzigc.a builtins.a > "$output/order" ;;
    *) usage ;;
esac
