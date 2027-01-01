#!/bin/sh
# Compare a real executable and dylib against independent Darwin linker
# observations. The modified fixtures are inputs only and never run.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/test-image.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build
    check=$tmp/target/debug/image
else
    check=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
cat > fixture.c <<'C'
extern int puts(const char *);
const unsigned char mk_test_table[] = {0x5a,0,0x80,0x11};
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
    "$check" index "$file" > index.json
    grep -q '"functions":\[\[' index.json
    [ "$("$check" export "$file" _makoto_core_entries)" = "$(symbol _makoto_core_entries)" ]
    [ "$("$check" entries "$file" core)" = "[[0,$(symbol _mk_fn0)],[2,$(symbol _mk_fn2)]]" ]
    "$check" ranges "$file" core > ranges.json
    jq -e --slurpfile idx index.json --argjson a "$(symbol _mk_fn0)" --argjson b "$(symbol _mk_fn2)" '
        map(.[0:2]) == [[0,$a],[2,$b]] and
        all(.[]; .[1:] as $tuple | ($tuple|length)==3 and
             ($idx[0].functions | any(. == $tuple)))' ranges.json >/dev/null
    echo '[["_mk_test_table",4]]' > request
    "$check" constants "$file" request > table
    jq -e --argjson addr "$(symbol _mk_test_table)" '.==[[$addr,"5a008011"]]' table >/dev/null
    for invalid in '[]' '[["_mk_test_table",0]]' '[["_mk_test_table",18446744073709551615]]' \
            '[["_mk_fn0",4]]' '[["_mk_test_table",1],["_missing",1]]' '[["_makoto_core_entries",4]]'; do
        echo "$invalid" > request
        reject constants "$file" request
    done
    reject export "$file" _missing
    # Validate the selected direct call against the linker and the
    # callee digest against the section bytes. Unrelated symbols and
    # ambiguous requests cannot stand in for a caller/callee pair.
    echo '["*main","_mk_fn0"]' > pair
    "$check" relink "$file" "$file" pair > comparison
    entry=$(symbol _mk_fn0)
    jq -er --argjson pc "$entry" '.functions[] | select(.[0]==$pc) | .[1]' index.json > base
    bytes=$(jq -er --argjson pc "$entry" '.functions[] | select(.[0]==$pc) | .[2]' index.json)
    dd if="$file" of=callee bs=1 skip="$(cat base)" count="$bytes" 2>/dev/null
    hash=$(shasum -a 256 callee | cut -c1-64)
    jq -e --arg pc "$(printf '0x%x' "$entry")" --arg hash "$hash" '
        .whole_file_identical and .image_sha256 == .rebuild_sha256 and
        .entry == $pc and .function_sha256 == $hash' comparison >/dev/null
    for bad in '[]' '["_main"]' '["_main","_missing"]' '["*","_mk_fn0"]' '["_main","_mk_fn2"]'; do
        echo "$bad" > pair
        reject relink "$file" "$file" pair
    done
    echo '["*mk_fn2","_mk_fn0"]' > selectors
    "$check" code "$file" selectors > bodies
    # Request fragments in reverse entry order, including an unaligned
    # slice. The raw result must be a single concatenation with no framing.
    a=$(symbol _mk_fn2)
    b=$(symbol _mk_fn0)
    printf '[[%s,4],[%s,3]]\n' "$a" "$((b+1))" > spans
    "$check" text "$file" spans > observed
    jq -r '.[0][1][0:8] + .[1][1][2:8]' bodies | xxd -r -p > expected
    cmp expected observed
    for bad in '[]' '{}' '[null]' "[[$a,0]]" "[[$a,4,0]]" "[[$a,-1]]" \
            "[[$a,4],[$a,18446744073709551615]]" "[[$a,4],[$(symbol _makoto_core_entries),1]]"; do
        echo "$bad" > spans
        reject text "$file" spans
    done
    for name in _mk_fn2 _mk_fn0; do
        addr=$(symbol "$name")
        offset=$(jq -r --argjson a "$addr" '.functions[] | select(.[0]==$a) | .[1]' index.json)
        size=$(jq -r --argjson a "$addr" '.functions[] | select(.[0]==$a) | .[2]' index.json)
        dd if="$file" bs=1 skip="$offset" count="$size" 2>/dev/null > expected
        jq -r --argjson a "$addr" '.[] | select(.[0]==$a) | .[1]' bodies | xxd -r -p > observed
        cmp expected observed
    done
    jq -e --argjson b "$(symbol _mk_fn2)" --argjson a "$(symbol _mk_fn0)" \
        'map(.[0]) == [$b,$a]' bodies >/dev/null
    for bad in '[]' '[""]' '["*"]' '["_mk_fn0","*fn0"]' '["_mk_fn0","_missing"]' \
            '["_makoto_core_entries"]' '[null]' '["_mk_fn0",3]' '{}'; do
        echo "$bad" > selectors
        reject code "$file" selectors
    done
done
# A lazy symbol pointer may have a rebase and a bind at the same address.
# Compare the accepted memcpy stub with the linker's own disassembly.
reject linkage fixture.dylib
cat > import.c <<'C'
extern void *memcpy(void *, const void *, unsigned long);
void *copy_bytes(void *out, const void *src, unsigned long n) {
    return memcpy(out, src, n);
}
C
cc -arch arm64 -Wl,-no_fixup_chains -fno-builtin -dynamiclib import.c -o import.dylib
"$check" linkage import.dylib > imports.json
otool -l import.dylib > commands
stub=$(awk '$1 == "sectname" { stub = ($2 == "__stubs") }
    stub && $1 == "addr" { print $2; exit }' commands)
test -n "$stub"
jq -e --argjson pc "$((stub))" '. == {imports: [[$pc, "_memcpy"]], probes: []}' imports.json >/dev/null
offset=$(awk '$1 == "sectname" { stub = ($2 == "__stubs") }
    stub && $1 == "offset" { print $2; exit }' commands)
test -n "$offset"
printf '\000\000\000\000' | dd of=import.dylib bs=1 seek="$((offset+8))" conv=notrunc 2>/dev/null
reject linkage import.dylib
# Verify that the transfer model binds each entry to the exact
# code bytes. Compare with the linker and extract each range again.
reject model fixture
cat > model.c <<'C'
const unsigned char mk_crc64_byte[] = {0, 1, 255};
__attribute__((noinline)) int mk_crc64_update(int value) { return value + 2; }
__attribute__((noinline)) int makoto_encode_prepared(int n) { return mk_crc64_update(n); }
C
cc -arch arm64 -Wl,-no_fixup_chains -Wl,-export_dynamic fixture.c model.c -o benchmark
nm benchmark > names
"$check" index benchmark > index.json
"$check" model benchmark > model.json
jq -e --argjson crc "$(symbol _mk_crc64_byte)" --slurpfile raw index.json '
    .crc_table==$crc and (.sections|length)==($raw[0].sections|length) and
    .starts==($raw[0].functions|map(.[0])) and
    .text_size==$raw[0].sections[$raw[0].text][3] and
    .patches==((.rebases + (.bindings | map(.[0]))) | unique) and
    (.bindings|map(.[1])|index("_puts")!=null)
' model.json > /dev/null
for entry in _makoto_encode_prepared _mk_crc64_update; do
    pc=$(symbol "$entry")
    test "$(jq -r --arg key "$entry" '.entries[$key][0]' model.json)" = "$pc"
    offset=$(jq -r --argjson pc "$pc" '.functions[] | select(.[0]==$pc) | .[1]' index.json)
    size=$(jq -r --argjson pc "$pc" '.functions[] | select(.[0]==$pc) | .[2]' index.json)
    dd if=benchmark bs=1 skip="$offset" count="$size" 2>/dev/null > instructions
    jq -r --arg key "$entry" '.entries[$key][1]' model.json | xxd -r -p > observed
    cmp instructions observed
done
cc -arch arm64 -Wl,-no_fixup_chains -Wl,-export_dynamic -Dmk_crc64_byte=other fixture.c model.c -o missing
reject model missing
reject model chained
nm fixture.dylib > names
"$check" layout chained > layout.json
grep -Eq '"entry":[1-9]' layout.json
reject index chained
reject layout fixture.dylib
for json in '{' '{}' '{"fns":[{}]}' '{"fns":[{"intrinsic":true}]}' \
            '{"fns":[{"intrinsic":null},{"intrinsic":null}]}'; do
    echo "$json" > wrong
    reject entries fixture.dylib wrong
    reject ranges fixture.dylib wrong
done
head -c 31 fixture.dylib > truncated
reject index truncated
otool -l fixture.dylib > commands
# Change one byte and require an ordinary diagnostic, not a trap.
damage() {
    [ -n "$1" ]
    cp fixture.dylib damaged
    printf '%b' "$2" | dd of=damaged bs=1 seek="$1" conv=notrunc 2>/dev/null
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
reject ranges damaged core
table=$(symbol _makoto_core_entries)
for pos in "$table" "$((table+8))" "$((table+16))"; do
    damage "$pos" '\377'
    "$check" index damaged > index.json
    reject entries damaged core
    reject ranges damaged core
done
echo "Mach-O layout, functions, exports, fixups and Core entry checks passed"

# Compare a linker-signed pre-UUID library with its loadable, signed
# counterpart. Keep the deployment, linkage and install name identical.
mkdir -p reference candidate
cat >loader.c <<'C'
#include <string.h>
const unsigned char mk_constants[] = {42,17,19};
__attribute__((noinline)) void copy_bytes(unsigned char *dst, const unsigned char *src, size_t n) {
    memcpy(dst, src, n);
}
void (*const makoto_core_entries[])(unsigned char *,const unsigned char *,size_t) = {copy_bytes};
C
# Keep the four literal words in a live function and assemble it once for
# both images. The inline version produced an empty table on macOS 15.
cat >literals.s <<'ASM'
.text
.p2align 2
.globl _literal_words
.no_dead_strip _literal_words
_literal_words:
    ldr q0, Lwords
    ret
.data_region
Lwords:
    .long 1,2,3,4
.end_data_region
    ret
.subsections_via_symbols
ASM
cc -arch arm64 -c literals.s -o literals.o
cc -arch arm64 -fno-builtin -D_FORTIFY_SOURCE=0 -c loader.c -o loader.o
range_offset() {
    otool -l "$1" > commands || return 1
    awk -v image="$1" -v mode="${2:-check}" '
        $1 == "cmd" { data = ($2 == "LC_DATA_IN_CODE"); count += data }
        data && $1 == "dataoff" { pos = $2 }
        data && $1 == "datasize" { size = $2 }
        END {
            if (mode == "probe" && count == 1 && pos ~ /^[0-9]+$/ && size ~ /^0$/) {
                print "empty"
                exit
            }
            if (count != 1 || pos !~ /^[0-9]+$/ || size != 8) {
                print image, "expected one 8-byte LC_DATA_IN_CODE entry, got", count+0, "commands, offset", pos, "size", size > "/dev/stderr"
                exit 1
            }
            print pos
        }
    ' commands
}
range_offset literals.o >/dev/null
link_loader() {
    cc -arch arm64 -dynamiclib "$@" -Wl,-no_fixup_chains,-data_in_code_info -Wl,-no_uuid -Wl,-adhoc_codesign \
        -install_name @rpath/library.dylib loader.o literals.o -o reference/library.dylib
    cc -arch arm64 -dynamiclib "$@" -Wl,-no_fixup_chains,-data_in_code_info -Wl,-no_adhoc_codesign \
        -install_name @rpath/norito loader.o literals.o -o candidate/library.dylib
}
link_loader
# Older Apple linkers can emit an empty table even with a valid input
# record. In that case link both fixtures with the classic Apple linker.
table=$(range_offset candidate/library.dylib probe)
if [ "$table" = empty ]; then
    echo "Empty data-in-code table, relinking both fixtures with ld_classic" >&2
    link_loader -Wl,-ld_classic
fi
range_offset reference/library.dylib >/dev/null
range_offset candidate/library.dylib >/dev/null
install_name_tool -id @rpath/library.dylib candidate/library.dylib
range_offset candidate/library.dylib >/dev/null
# signature.mkt checks 16 KiB pages and an empty eight-byte CMS wrapper.
# macOS 15 otherwise reserves 18,000 bytes for that wrapper, expanding
# __LINKEDIT by a page and changing the segment layout under comparison.
codesign --sign - --identifier library.dylib --pagesize 16384 --signature-size 8 \
    --timestamp=none candidate/library.dylib
codesign --verify --strict candidate/library.dylib
ref=$(shasum -a 256 reference/library.dylib | cut -f1 -d' ')
printf '{"image_sha256":"%s"}\n' "$ref" >reference.json
h=$(shasum -a 256 reference.json | cut -f1 -d' ')
a=reference/library.dylib
b=candidate/library.dylib
if ! "$check" compare "$a" "$b" > comparison.json; then
    for image in "$a" "$b"; do
        codesign --display --verbose=4 "$image" >&2
        otool -l "$image" > "$image.commands"
    done
    diff -u "$a.commands" "$b.commands" >&2 || :
    exit 1
fi
"$check" loader "$a" "$b" reference.json "$h" > loader.json
jq -e --arg ref "$ref" --arg candidate "$(shasum -a 256 "$b" | cut -f1 -d' ')" \
    --arg receipt "$h" --slurpfile comparison comparison.json '
    .reference_image_sha256==$ref and .image_sha256==$candidate and
    .reference_receipt_sha256==$receipt and
    (del(.reference_receipt_sha256,.mutation_controls)==$comparison[0]) and
    (.mutation_controls | keys)==["call_binding","codesign_page_hash","constant","header_flags","instruction","relocated_data"] and
    [.code_signatures[].profile]==["ld ad-hoc","codesign ad-hoc"] and
    (.bindings|any(.symbol=="_memcpy")) and (.uuid|length)==36' loader.json >/dev/null
# Check the two signed extents against the linker layout. The reference
# CodeDirectory has a single index entry at byte 12 of its SuperBlob.
otool -l "$a" > commands
section=$(awk '$1=="sectname" {text=($2=="__text")} text && $1=="size" {print $2;exit}' commands)
segment=$(awk '$1=="segname" {text=($2=="__TEXT")} text && $1=="filesize" {print $2;exit}' commands)
version=$(awk '$1=="cmd" {build=($2=="LC_BUILD_VERSION")} build && $1=="version" {print $2;exit}' commands)
signature=$(awk '$1=="cmd" {sig=($2=="LC_CODE_SIGNATURE")} sig && $1=="dataoff" {print $2;exit}' commands)
[ -n "$section" ] && [ -n "$segment" ] && [ -n "$version" ] && [ -n "$signature" ] || exit 1
section=$((section))
[ "$section" -gt 0 ] && [ "$section" -lt "$segment" ] || exit 1
case "$version" in
    955.13|955.13.0) limit=$segment; wrong=$section ;;
    *) limit=$section; wrong=$segment ;;
esac
jq -e --argjson ld "$limit" --argjson signed "$segment" \
    '[.code_signatures[].exec_segment_limit] == [$ld, $signed]' loader.json >/dev/null
# Changing this field leaves every hashed page intact. Only one of the
# two sizes is valid for the recorded linker.
directory=$(xxd -p -s "$((signature+16))" -l 4 "$a")
cp "$a" damaged
printf '%016x' "$wrong" | xxd -r -p |
    dd of=damaged bs=1 seek="$((signature+0x$directory+72))" conv=notrunc 2>/dev/null
reject compare damaged "$b"
echo "Verified linker $version executable extent $limit and refused $wrong"
reject compare "$a" "$a"
reject compare "$b" "$a"
reject loader "$a" "$b" reference.json "$ref"
printf '{"build":{"image_sha256":"%s"}}\n' "$ref" >nested
"$check" loader "$a" "$b" nested "$(shasum -a 256 nested | cut -f1 -d' ')" >/dev/null
printf '{"image_sha256":"%s","image_sha256":"%s"}\n' "$ref" "$ref" >duplicate
reject loader "$a" "$b" duplicate "$(shasum -a 256 duplicate | cut -f1 -d' ')"
# Corrupt the signature container while preserving the Mach-O layout.
pos=$(otool -l "$b" | awk '$2=="LC_CODE_SIGNATURE" {sig=1} sig && $1=="dataoff" {print $2;exit}')
[ -n "$pos" ]
cp "$b" damaged
printf '\000' | dd of=damaged bs=1 seek="$pos" conv=notrunc 2>/dev/null
reject compare "$a" damaged
echo "Darwin loader comparison and all six altered images checked"

# Shorten the literal range, then move its start while keeping its end.
# The number of ranges stays the same. Every copy is signed again, so an
# unchanged one must still pass and the range is the only other difference.
pos=$(range_offset "$b")
# Darwin od versions differ in whitespace and zero padding. Read each
# unsigned field in decimal before doing shell arithmetic.
start=$(od -An -tu4 -j "$pos" -N 4 "$b" | awk 'NF {print $1+0}')
length=$(od -An -tu2 -j "$((pos+4))" -N 2 "$b" | awk 'NF {print $1+0}')
if [ "$length" != 16 ] || [ -z "$start" ] ||
    [ "$(xxd -p -s "$start" -l 16 "$b")" != 01000000020000000300000004000000 ]; then
    echo "Expected four literal words at the recorded offset, got start=$start length=$length" >&2
    exit 1
fi
for change in '0 0' '0 4' '4 4'; do
    lo=$((start + ${change% *}))
    n=$((length - ${change#* }))
    cp "$b" damaged
    printf '%02x%02x%02x%02x%02x%02x' "$((lo & 255))" "$((lo >> 8 & 255))" \
        "$((lo >> 16 & 255))" "$((lo >> 24 & 255))" "$((n & 255))" "$((n >> 8))" |
        xxd -r -p | dd of=damaged bs=1 seek="$pos" conv=notrunc 2>/dev/null
    codesign --force --sign - --identifier library.dylib --pagesize 16384 --signature-size 8 \
        --timestamp=none damaged 2>err || { cat err >&2; exit 1; }
    "$check" index damaged >/dev/null
    if [ "$change" = '0 0' ]; then
        "$check" compare "$a" damaged >/dev/null
    else
        reject compare "$a" damaged
        grep -q 'changed dynamic bindings, fixups, exports or instruction ranges' err || { cat err >&2; exit 1; }
    fi
done
echo 'Literal range start and length changes refused'

# A timing image has three separately named entries. Compare the
# projection with the linker names and the complete decoded index.
cat > timing.c <<'C'
extern int puts(const char *);
__attribute__((noinline)) int sample_4main6corpus10ref_record(void) { return puts("timed"); }
__attribute__((noinline)) int sample_4core5slice5index16slice_index_fail(void) { return 17; }
__attribute__((noinline)) int sample_4core9panicking9panic_fmt(void) { return 23; }
int (*const entries[])(void) = {sample_4main6corpus10ref_record,
    sample_4core5slice5index16slice_index_fail, sample_4core9panicking9panic_fmt};
int main(void) { return 0; }
C
cc -arch arm64 -Wl,-no_fixup_chains -Wl,-export_dynamic timing.c -o timing.fixture
"$check" index timing.fixture > timing-index.json
"$check" timing timing.fixture > timing.json
nm timing.fixture >names
jq -e --slurpfile index timing-index.json \
    --argjson loop "$(symbol _sample_4main6corpus10ref_record)" \
    --argjson fail "$(symbol _sample_4core5slice5index16slice_index_fail)" \
    --argjson panic "$(symbol _sample_4core9panicking9panic_fmt)" \
    --argjson text "$("$check" text-size timing.fixture)" '
    $index[0] as $x |
    length == 17 and .[0] == $loop and .[3] == $fail and .[6] == $panic and
    .[0:3] == ($x.functions[] | select(.[0] == $loop)) and
    .[3:6] == ($x.functions[] | select(.[0] == $fail)) and
    $text == $x.sections[$x.text][3] and .[13] and
    .[14] == ([$x.patches[] | select(length == 1) | .[0]] | unique) and
    .[15] == ([$x.patches[] | select(length == 5) | .[0]] | unique) and
    ([.[16][] | select(.[0] == $loop) | .[1]] == ["5f73616d706c655f346d61696e36636f7270757331307265665f7265636f7264"])' \
    timing.json >/dev/null
reject timing fixture
echo 'Timing entries, text extents and fixup sets checked'
