#!/bin/sh
# Resolve an isolated import from each standard module. Count the
# checked proposals in each closure, including shared dependencies.
set -eu
bin=${BIN:-target/selfhost}
driver=$bin/makoto-package
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-standard.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$tmp/src"
cat > "$tmp/Kamotsu.toml" <<'EOF'
[package]
name = "probe"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[capabilities]
io = true
fs = true
env = true
net = true
alloc = true
time = true
rand = true
thread = true
EOF
run() {
    set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST -pthread "$1"
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    if grep -q '^#include <openssl/ssl.h>$' "$tmp/program.c"; then
        prefix=${OPENSSL_PREFIX:-}
        if [ -z "$prefix" ] && command -v pkg-config >/dev/null 2>&1; then
            prefix=$(pkg-config --variable=prefix openssl 2>/dev/null || :)
        fi
        if [ -n "$prefix" ]; then set -- "$@" "-I$prefix/include" "-L$prefix/lib"; fi
        set -- "$@" -lssl -lcrypto
    fi
    "${CC:-cc}" "$@" -o "$tmp/program"
    "$tmp/program"
}
while read -r name item modules examples; do
    printf 'use std::%s::%s;\nfn main() {}\n' "$name" "$item" > "$tmp/src/main.mkt"
    "$driver" lock "$tmp" > "$tmp/pin"
    "$driver" locked "$tmp" "$tmp/pin" > "$tmp/input"
    grep -Fxq "#file __std_$name" "$tmp/input"
    [ "$(grep -c '^#file ' "$tmp/input")" -eq "$modules" ]
    for mode in build-locked build-checked-locked; do
        "$driver" "$mode" "$tmp" "$tmp/pin" > "$tmp/program.c"
        if [ "$mode" = build-checked-locked ]; then
            "$bin/makoto-checked" < "$tmp/input" > "$tmp/direct.c"
            cmp "$tmp/program.c" "$tmp/direct.c"
            [ "$(grep -c '^m_bool admitted=1;' "$tmp/program.c")" -eq "$examples" ]
        fi
        run "$tmp/program.c"
    done
    echo "$name passed both locked builds with $examples checked proposals."
done <<'CLIENTS'
bench order 3 38
bigint abs 1 15
binary64 from_u64 1 15
binary_io read_le 1 3
bit_text hexadecimal 2 22
byte_fields identifier 1 24
byte_index sort_unique 1 5
byte_writer writer 3 30
bytes append 1 16
cmp Ordering 1 4
collections HashMap 2 21
csv field 2 28
decimal parse_u64 1 12
env snapshot 1 4
float_parse ratio 1 12
fs read 2 22
hex append_padded_u64 2 24
json end 1 30
json_string decode 3 40
json_text compact 2 23
json_value unsigned 6 107
leb128 unsigned 1 8
little_endian load32 1 11
mt19937 seed 1 13
net connect 1 6
path join 1 4
sha256 hex 1 3
shell_words split 1 8
source_text compact 2 47
statistics sort_u64 2 23
string String 1 12
uint from_u128 1 73
utf8 valid 1 7
CLIENTS
