#!/bin/sh
# Resolve an isolated import from each standard module. Count the
# checked proposals in each closure, including shared dependencies.
set -eu
export LC_ALL=C
bin=${BIN:-target/toolchain}
driver=$bin/makoto-package
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
payloads=0
case ${1:-} in
    '') discover=0 ;;
    --discover) discover=1; shift ;;
    --payloads) discover=0; payloads=1; shift ;;
    *) echo "usage: $0 [--discover|--payloads [MODULE]]" >&2; exit 2 ;;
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
sh "$here/maintainer/build-closure-reader.sh" "$bin" "$tmp"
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
client() {
    printf 'use std::%s::%s;\nfn main() {}\n' "$1" "$2" > "$tmp/src/main.mkt"
    "$driver" lock "$tmp" > "$tmp/pin"
    "$driver" locked "$tmp" "$tmp/pin" > "$tmp/input"
    grep -Fxq "#file __std_$1" "$tmp/input"
}

# The candidate is a comparison only. Both issuance and replay must use
# the independently qualified pin, even if this is a single-module run.
payload_sweep() {
    archive=$here/maintainer/standard-payloads
    derive=$bin/makoto-derive
    cut -d ' ' -f1 "$archive" > "$tmp/names"
    cut -d ' ' -f1,2 "$tmp/pinned" > "$tmp/imports"
    sort -cu "$tmp/names"
    while read -r name item receipt profile source input goals count extra; do
        test -z "$extra" && test "$profile" = makoto-source-payload/2 || exit 1
        if [ "$#" = 1 ] && [ "$1" != "$name" ]; then continue; fi
        grep -Fxq "$name $item" "$tmp/imports"
        client "$name" "$item"
        "$bin/makoto-validate" < "$tmp/input" > "$tmp/validated"
        test ! -s "$tmp/validated"
        test "makoto-seed/1 $source" = "$(cat "$tmp/pin")"
        printf '%s %s %s %s %s\n' "$profile" "$source" "$input" "$goals" "$count" > "$tmp/reference"
        "$derive" source-payload-candidate-v2 "$tmp" > "$tmp/candidate"
        cmp "$tmp/reference" "$tmp/candidate"
        "$derive" issue-payload-v2 "$tmp" "$tmp/reference" > "$tmp/proofs"
        "$derive" source-payload-v2 "$tmp" "$tmp/reference" "$tmp/proofs" > "$tmp/replay"
        test "$(wc -l < "$tmp/proofs")" -eq "$count"
        test "$("$tmp/check" receipt "$tmp/proofs")" = "$receipt"
        echo "$name replayed $count proofs and reproduced the serialized evidence."
        roots=$((roots + 1))
        total=$((total + count))
    done < "$archive"
    test "$roots" -gt 0 || { echo 'No qualified import selected.' >&2; exit 1; }
    if [ "$#" = 0 ]; then
        test "$roots" = 23
        test "$total" = 3572
        printf 'Replayed %s source proofs across %s locked imports.\n' "$total" "$roots"
    fi
}

exercise() {
    while read -r name item modules examples declared; do
        if [ "$#" = 1 ] && [ "$1" != "$name" ]; then continue; fi
        client "$name" "$item"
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
affine_bits constant 1 26
arm64_encoding branch 2 204
arm64_flags arithmetic 1 32
arm64_store base 2 59
bdd Diagram 5 211
bench order 3 137
big_bits load_le 1 34
big_endian load_uint 1 16
bigint abs 1 15
binary64 from_u64 1 15
binary_conversion Conversion 1 36
binary_io write_frame 1 8
bit_fields rotate_left32 1 138
bit_text hexadecimal 2 128
byte_fields Span 2 257
byte_index Key 1 15
byte_map Map 3 128
byte_pattern Hit 3 263
byte_pool Pool 3 145
byte_ranges claim 1 23
byte_writer Writer 5 307
bytes append 1 94
c_tokens next 5 424
cartesian size 1 14
cmp Ordering 1 4
cnf satisfiable 2 121
coff Table 4 309
collections HashMap 2 21
core_abi layout64 7 401
core_body executable 15 814
core_ranges Entry 7 401
core_sites Sites 11 629
crc64_xz extend 1 11
csv Field 2 106
csv_record Record 7 337
decimal digits 2 198
decimal_field canonical 2 120
diagnostics line_number 5 418
directory names 2 96
duration_text seconds 3 213
env Snapshot 2 104
file_args path_argument 3 110
file_buffer refill 1 5
file_manifest ordered_paths 24 1159
file_snapshot read 5 171
file_tree files 6 206
fixed_width bounds 1 17
float_parse ratio 1 12
float_shortest shortest 7 421
float_text exact 9 384
frequency Entry 2 107
fs read 1 12
git_tree regular_files 5 287
graph preorder 1 94
hex parse_u64 2 152
index_rows parse 4 380
integer unsigned_abs_i128 1 47
integer_interval interval 2 61
integer_literal unsigned 2 122
integer_vector equal 1 30
json end 1 38
json_array octets 17 1222
json_diff changed_keys 10 464
json_display diagnostic 8 375
json_edit replace_value 13 867
json_file ordered 17 715
json_filter object_offsets 13 651
json_groups group 15 700
json_lines strings 9 532
json_matrix decimal_strings 12 787
json_members add 16 881
json_numbers u32_array 4 249
json_object Index 9 455
json_order sorted_ascii 13 671
json_pointer resolve 10 482
json_pool Table 15 722
json_string decode 3 149
json_text compact 2 124
json_value encoded 6 388
lean_reports AxiomReport 8 538
lean_sources module_name 25 1216
lean_tokens identifier 7 517
leb128 Word 1 8
line_diff unified 9 540
little_endian load16 1 42
macho Table 4 324
makoto_artifact matches_core 18 793
makoto_digest v1 6 254
mt19937 seed 1 34
net TcpStream 1 13
partial_bits Word 1 47
path join 2 145
permutation order_u64 4 165
random_seed version_two 2 11
ratio Fraction 1 11
rust_tokens scan 5 460
sha256 hex 1 21
sha256_ranges digest 2 32
sha512 digest 1 6
shake256 digest 3 140
shell_words split 1 8
signed_decimal parse_integer 4 161
source_text compact 3 377
source_tokens next 4 356
source_tree digest 14 456
statistics sort_u64 2 29
string String 1 12
symbolic_bits constant 1 54
symbolic_bytes Word 1 62
template render 3 281
u64_set normalize 3 54
uint U256 1 73
unicode printable 4 270
ustar Entry 3 153
utf8 valid 1 29
word_search find_le32 2 49
xorshift64 draw 1 8
zip Member 5 189
CLIENTS
cut -d ' ' -f1 "$tmp/pinned" | sort > "$tmp/expected"
cut -d ' ' -f1 "$tmp/list" | sort > "$tmp/actual"
cmp "$tmp/expected" "$tmp/actual"
if [ "$payloads" = 1 ]; then
    payload_sweep "$@"
    exit 0
fi
exercise < "$tmp/pinned"
