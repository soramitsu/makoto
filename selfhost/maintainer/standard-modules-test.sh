#!/bin/sh
# Resolve an isolated import from each standard module. Count the
# checked proposals in each closure, including shared dependencies.
set -eu
export LC_ALL=C
bin=${BIN:-target/selfhost}
driver=$bin/makoto-package
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
case ${1:-} in
    '') discover=0 ;;
    --discover) discover=1; shift ;;
    *) echo "usage: $0 [--discover [MODULE]]" >&2; exit 2 ;;
esac
test "$#" -le 1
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
    set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST -DMAKOTO_REQUIRE_ALL_EXAMPLES -pthread "$1"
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
cp "$here/maintainer/standard-closure.mkt" "$tmp/main.mkt"
for suffix in mkt spec.mkt; do
    cp "$here/tools/files.$suffix" "$here/tools/standard.$suffix" "$here/src/lex.$suffix" "$tmp/"
done
sh "$here/input.sh" "$tmp" files lex standard > "$tmp/input"
"$bin/makoto-seed" < "$tmp/input" > "$tmp/tool.c"
"${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types "$tmp/tool.c" -o "$tmp/check"
"$tmp/check" list > "$tmp/list"

# Control for multi-line examples, primitive receivers and false counts
# from comments or strings. Missing subjects must fail the count.
cat > "$tmp/sample" <<'MKT'
// example ignored()
/* example ignored() */
example u64::clone(7) == 7;
example
   contains(b"example ignored()") admits true;
MKT
test "$("$tmp/check" count "$tmp/sample")" = 2
printf 'example (x);\n' > "$tmp/sample"
if "$tmp/check" count "$tmp/sample" > /dev/null; then exit 1; fi

roots=0
total=0
checked=0
exercise() {
    while read -r name item modules examples declared; do
        if [ "$#" = 1 ] && [ "$1" != "$name" ]; then continue; fi
        printf 'use std::%s::%s;\nfn main() {}\n' "$name" "$item" > "$tmp/src/main.mkt"
        "$driver" lock "$tmp" > "$tmp/pin"
        "$driver" locked "$tmp" "$tmp/pin" > "$tmp/input"
        grep -Fxq "#file __std_$name" "$tmp/input"
        count=$("$tmp/check" count "$tmp/input")
        expected=$count
        if [ "$discover" = 0 ]; then
            [ "$(grep -c '^#file ' "$tmp/input")" -eq "$modules" ]
            [ "$count" -eq "${declared:-$examples}" ]
            expected=$examples
        fi
        for mode in build-locked build-checked-locked; do
            "$driver" "$mode" "$tmp" "$tmp/pin" > "$tmp/program.c"
            if [ "$mode" = build-checked-locked ]; then
                "$bin/makoto-checked" < "$tmp/input" > "$tmp/direct.c"
                cmp "$tmp/program.c" "$tmp/direct.c"
                emitted=$(grep -c '^m_bool admitted=1;' "$tmp/program.c" || :)
                if [ "$emitted" != "$expected" ]; then
                    echo "$name emitted $emitted of $expected examples" >&2
                    exit 1
                fi
            fi
            run "$tmp/program.c"
        done
        echo "$name passed both locked builds with $emitted of $count proposals checked."
        roots=$((roots + 1))
        total=$((total + count))
        checked=$((checked + emitted))
    done
    test "$roots" -gt 0
    printf 'Ran %s locked clients and %s of %s linked examples.\n' "$roots" "$checked" "$total"
}
if [ "$discover" = 1 ]; then
    exercise "$@" < "$tmp/list"
    exit 0
fi
# Pin both the number emitted by the installed compiler and, where
# different, the number declared. Discovery requires all declarations.
cat > "$tmp/pinned" <<'CLIENTS'
arm64_encoding branch 2 179
bench order 3 102
big_bits load_le 1 28
big_endian load_uint 1 16
bigint abs 1 15
binary64 from_u64 1 15
binary_io read_le 1 3
bit_fields rotate_right64 1 129
bit_text hexadecimal 2 73
byte_fields Span 2 201
byte_index Key 1 15
byte_pattern Hit 2 86
byte_pool Pool 3 99
byte_ranges claim 1 23
byte_writer Writer 5 263
bytes append 1 59
c_tokens next 5 338
cartesian size 1 14
cmp Ordering 1 4
cnf satisfiable 2 86
coff Table 4 253
collections HashMap 2 21
crc64_xz extend 1 11
csv Field 2 71
csv_record Record 7 293
decimal digits 2 163
decimal_field canonical 2 85
diagnostics line_number 5 362
directory names 2 61
env Snapshot 2 69
file_args path_argument 3 73
file_buffer refill 1 5
file_manifest ordered_paths 24 1058
file_snapshot read 5 131
file_tree files 6 160
fixed_width bounds 1 17
float_parse ratio 1 12
float_shortest shortest 7 377
float_text exact 9 334
frequency Entry 2 72
fs read 2 69
git_tree regular_files 5 243
graph preorder 1 82
hex parse_u64 2 108
integer unsigned_abs_i128 1 37
integer_interval interval 2 61
integer_literal unsigned 2 87
integer_vector equal 1 30
json end 1 38
json_array octets 16 1066
json_diff changed_keys 10 429
json_edit replace_value 12 763
json_file ordered 17 666
json_filter object_offsets 13 607
json_groups group 15 656
json_lines strings 9 467
json_matrix decimal_strings 12 722
json_members add 16 806
json_numbers u32_array 4 214
json_object Index 9 420
json_order sorted_ascii 13 627
json_pointer resolve 10 447
json_pool Table 15 657
json_string decode 3 114
json_text compact 2 89
json_value encoded 6 353
lean_reports AxiomReport 8 464
lean_sources module_name 25 1101
lean_tokens identifier 7 452
leb128 Word 1 8
line_diff unified 9 464
little_endian load16 1 42
makoto_artifact matches_core 18 747
makoto_digest v1 6 208
mt19937 seed 1 34
net TcpStream 1 13
path join 2 110
permutation order_u64 4 120
random_seed version_two 2 11
ratio Fraction 1 11
rust_tokens scan 5 385
sha256 hex 1 21
sha256_ranges digest 2 32
sha512 digest 1 6
shake256 digest 3 105
shell_words split 1 8
signed_decimal parse_integer 4 120
source_text compact 3 310
source_tokens next 4 290
source_tree digest 14 396
statistics sort_u64 2 23
string String 1 12
symbolic_bits constant 1 37
symbolic_bytes Word 1 62
template render 3 246
u64_set normalize 3 36
uint U256 1 73
unicode printable 4 226
ustar Entry 3 118
utf8 valid 1 29
word_search find_le32 2 49
xorshift64 draw 1 8
zip Member 5 154
CLIENTS
cut -d ' ' -f1 "$tmp/pinned" | sort > "$tmp/expected"
cut -d ' ' -f1 "$tmp/list" | sort > "$tmp/actual"
cmp "$tmp/expected" "$tmp/actual"
exercise < "$tmp/pinned"
