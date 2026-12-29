#!/bin/sh
# Independent Ukehi inventories for a byte classifier and selected
# HTTP field obligations. Exercise source regeneration and replay
# with the classifiers under unrelated package and function names.
set -eu
derive=$1
driver=$2
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

check() {
    expected=$1
    shift
    code=0
    "$derive" "$@" > "$work/out" 2> "$work/err" || code=$?
    if [ "$code" != "$expected" ]; then
        echo "Expected $expected, got $code for $*" >&2
        cat "$work/err" >&2
        exit 1
    fi
    if [ "$expected" = 1 ]; then test ! -s "$work/out"; fi
}
digest() {
    if command -v sha256sum >/dev/null 2>&1; then hash=$(sha256sum < "$1")
    else hash=$(shasum -a 256 < "$1")
    fi
    echo "$hash" | cut -d' ' -f1
}

pkg=$work/glyph
mkdir -p "$pkg/src"
cat > "$pkg/Kamotsu.toml" <<'MANIFEST'
[package]
name = "glyph"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.1.0"

[library]
modules = ["glyph"]
MANIFEST
cat > "$pkg/src/glyph.spec.mkt" <<'SPEC'
spec fn accepted(byte: u8) -> bool {
    (65 <= byte <= 90) || byte == 95
}

pub fn decode(byte: u8) -> Option<u8>
    ensures (result != None) == accepted(byte)
    ensures match result {
        Some(v) => v == byte,
        None => byte != 95,
    };

example decode(65u8) == Some(65u8);
SPEC
cat > "$pkg/src/glyph.mkt" <<'BODY'
pub fn decode(byte: u8) -> Option<u8> {
    if byte >= 65 && byte <= 90 { return Some(byte); }
    if byte == 95 { return Some(byte); }
    None
}
BODY
wrong=$work/wrong
cp -R "$pkg" "$wrong"
sed 's/if byte == 95/if byte == 94/' "$pkg/src/glyph.mkt" > "$wrong/src/glyph.mkt"

# Each inventory comes from export_identity_inventory on the named
# source tree. Source hashes come from the package source lock.
echo 'makoto-source-archive/14 archive-coverage-v165 sha256:663e9e3e5398a9b634e6171b01ed8e54163000bea4bc11f5677b72ee4873a1f0 sha256:7ef60ed6bd9d0939c9c5e44ec39f64cfcac30e93879736ffb2e982902775ef2c 8' > "$pkg.pin"
echo 'makoto-source-archive/14 archive-coverage-v165 sha256:05d08c764a2d97970ee6d0a88cc6a3f5957a65ffaf49a817ad18f03d229ba1c2 sha256:f166ad5dabd91411b4b53aebf4c33d37e145ab655eeaa45bbde2be0aa812b83d 8' > "$wrong.pin"

check 0 source-archive-v14 "$pkg" "$pkg.pin"
grep -q '^total 8 .* byte_pred 2 byte_example 1 .* open 0$' "$work/out"
"$derive" issue-selections-v14 "$pkg" "$pkg.pin" > "$pkg.wire"
test "$(digest "$pkg.wire")" = 0196cebb52157bb7a56bee8d1b692bf9ed4e3a14ab006daeda2e0bcf6a431cd6
test "$(grep -c '"method":189}' "$pkg.wire")" = 2
grep -Fq '"id":"glyph::@example1#d.example.2","profile":"makoto-source-selection/14","method":190}' "$pkg.wire"
check 0 source-selections-v14 "$pkg" "$pkg.pin" "$pkg.wire"
printf '8 declared library source proofs independently replayed.\n' | cmp - "$work/out"
"$driver" lock "$pkg" > "$pkg.lock"
for mode in build build-checked; do
    "$driver" "$mode-locked" "$pkg" "$pkg.lock" > "$work/plain.c"
    "$derive" source-archive-v14 "$pkg" "$pkg.pin" "--$mode" > "$work/source.c"
    "$derive" source-selections-v14 "$pkg" "$pkg.pin" "$pkg.wire" "--$mode" > "$work/replayed.c"
    test -s "$work/plain.c"
    cmp "$work/plain.c" "$work/source.c"
    cmp "$work/plain.c" "$work/replayed.c"
done

check 3 source-archive-v14 "$wrong" "$wrong.pin"
grep -q '^total 8 .* byte_pred 1 byte_example 1 .* open 3$' "$work/out"
grep -Fxq 'open glyph::decode#s11.postcondition.1' "$work/out"
check 3 source-archive-v14 "$wrong" "$wrong.pin" --build-checked
test ! -s "$work/out"
check 1 issue-selections-v14 "$wrong" "$wrong.pin"
check 1 source-selections-v14 "$wrong" "$pkg.pin" "$pkg.wire" --build

# The edit changes four claims. Rebind the selection base and those
# goal hashes to the independent inventory of the altered source.
sed -e 's/"base":"sha256:[0-9a-f]*"/"base":"sha256:831ecd914a7affe58907c09ef77c0084729f136843b7ff3e94593b1b4a50210e"/' \
    -e '3s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:87bb079bc0c6716651d217b0fb55161e41e395cd17a7be3fea2ac557b42f7e34"/' \
    -e '4s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:a50bc33c9ab0d81c6af9feb96fc7993be9a8f13bf85c60da67312151fdf00f29"/' \
    -e '5s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:3280c03b984d329169690a108b01b3986a16bc0d56a0b4378d2ff4e139afbfd7"/' \
    -e '6s/"goal":"sha256:[0-9a-f]*"/"goal":"sha256:c08dd4f81fa95a02ed1c948f63e347185ef667792b643243f9d067a714387285"/' \
    "$pkg.wire" > "$wrong.wire"
check 1 source-selections-v14 "$wrong" "$wrong.pin" "$wrong.wire" --build-checked

for edit in '1s/189}/190}/' '8s/190}/189}/' '1s/189}/0189}/' '8d'; do
    sed "$edit" "$pkg.wire" > "$work/changed"
    check 1 source-selections-v14 "$pkg" "$pkg.pin" "$work/changed" --build
done

# Exact definitions with the 20 http_field claims left open at v164.
# Extracted in inventory order from export_identity_inventory, whose
# complete NUL-framed output has SHA-256
# 6909695dfe86fb00b1091f111a8379e8d1a1e7ceb3d37a3c92a51f372baa0ef7.
gzip -dc "$here/maintainer/http-field/claims.gz" > "$work/claims"
pin=f19d20d89097b94ed3e0feb43948724de7ad81ed781f8f4ab675bd9a2809cab1
test "$(digest "$work/claims")" = "$pin"
check 3 archive-coverage-v164 "$work/claims" "$pin"
grep -q '^total 20 .* open 20$' "$work/out"
check 3 archive-coverage-v165 "$work/claims" "$pin"
grep -q '^total 20 .* byte_pred 3 byte_example 1 .* open 16$' "$work/out"
check 3 archive-coverage-v166 "$work/claims" "$pin"
grep -q '^total 20 .* byte_prefixes 0 open 20$' "$work/out"
methods() {
    grep -q '^total 20 .* byte_pred 3 byte_example 1 .* open 0$' "$work/out"
    grep -q ' enum_tail_case 5 enum_tail_example 1 ' "$work/out"
    grep -q ' scan_validation_case 2 scan_mapping_case 4 scan_map_example 1 scan_trace_writes 1 scan_trace_reads 2 ' "$work/out"
}
check 0 archive-coverage-v167 "$work/claims" "$pin"
methods

# Rename the modules, binders, predicates, type and constructors in
# both the definitions and the statements. All methods must still apply.
tr '\000' '\037' < "$work/claims" | sed '
    s/http_field/rules/g
    s/normalize_name/convert/g
    s/sf_token/sf_alpha/g
    s/sf_fits_name/sf_fits/g
    s/sf_name_tail/sf_suffix/g
    s/sf_lower/sf_map/g
    s/T_ValueKind/T_Result/g
    s/sf_value_tail/sf_classify/g
    s/v_Invalid/v_Bad/g
    s/v_Opaque/v_High/g
    s/v_Text/v_Ascii/g
    s/x0_start/x0_begin/g
    s/x0_out/x0_dest/g
    s/x0_data/x0_source/g
' | tr '\037' '\000' > "$work/renamed"
check 0 archive-coverage-v167 "$work/renamed" "$(digest "$work/renamed")"
methods

# Unpack only this fixed fixture. It has no unit separator, and no
# trailing LF in a statement. Check byte identity before any edits.
tr '\000' '\037' < "$work/claims" | awk -v dir="$work" '
    BEGIN { RS = "\037" }
    NR == 1 { printf "%s", $0 > (dir "/defs"); next }
    NR % 2 == 0 { key = $0; next }
    {
        n = int(NR / 2)
        printf "%s", $0 > (dir "/" n)
        printf "%s", key > (dir "/key" n)
    }
'
pack() {
    printf '%s\000%s\000' "$(cat "$work/key$1")" "$(cat "$2")"
}
cat "$work/defs" > "$work/packed"
printf '\000' >> "$work/packed"
i=1
while [ "$i" -le 20 ]; do
    pack "$i" "$work/$i" >> "$work/packed"
    i=$((i+1))
done
cmp "$work/packed" "$work/claims"

# Keep each original ID and replace a premise, operation, return
# value or assertion in each statement. Recompute the archive pin.
cat "$work/defs" > "$work/changed"
printf '\000' >> "$work/changed"
mutate() {
    sed "$2" "$work/$1" > "$work/edit"
    if [ "$(cat "$work/edit")" = "$(cat "$work/$1")" ]; then exit 1; fi
    pack "$1" "$work/edit" >> "$work/changed"
}
mutate 1 '15s/≠/=/'
mutate 2 '22s/57 : Int/58 : Int/'
mutate 3 '94s/t32_2 = false/t32_2 = true/'
mutate 4 's/t19_0 + (1 : Int)/t19_0 + (2 : Int)/'
mutate 5 's/t17_0 = true/t17_0 = false/'
mutate 6 's/(Makoto.Seq.update x1_out t24_0 t25_0)/(Makoto.Seq.update x1_out t24_0 x0_b)/'
mutate 7 's/t29_0 = (some t28_0)/t29_0 = (none : Option Int)/'
mutate 8 's/x0_start + b0_j/x0_end + b0_j/'
mutate 9 's/x0_end - x0_start) ≤ b1_j/x0_start - x0_end) ≤ b1_j/'
mutate 10 's/t6_0 = MakotoPkg.m_http_field.T_ValueKind.v_Text/t6_0 = MakotoPkg.m_http_field.T_ValueKind.v_Invalid/'
mutate 11 's/x0_i = x0_start/x0_i = x0_end/'
mutate 12 's/(128 : Int)/(129 : Int)/'
mutate 13 's/v_Invalid/v_Text/g'
mutate 14 's/t7_0 = false/t7_0 = true/'
mutate 15 '71s/(some (3 : Int))/(some (2 : Int))/'
mutate 16 '72s/(97 : Int)/(65 : Int)/'
mutate 17 '73s/v_Invalid/v_Text/'
mutate 18 's/97 : Int/98 : Int/g'
mutate 19 's/122 : Int/124 : Int/'
mutate 20 's/v_Opaque/v_Text/g'
check 3 archive-coverage-v167 "$work/changed" "$(digest "$work/changed")"
grep -q '^total 20 .* open 20$' "$work/out"
check 1 archive-coverage-v167 "$work/changed" "$pin"

# Keep individual claims unchanged but alter a definition they need.
change_definition() {
    sed "$2" "$work/defs" > "$work/edit"
    if cmp -s "$work/edit" "$work/defs"; then exit 1; fi
    printf '\000' >> "$work/edit"
    pack "$1" "$work/$1" >> "$work/edit"
    check 3 archive-coverage-v167 "$work/edit" "$(digest "$work/edit")"
    grep -q '^total 1 .* open 1$' "$work/out"
}
change_definition 1 '18s/(65 : Int)/(66 : Int)/'
change_definition 17 '32s/x0_at + (1 : Int)/x0_at + (2 : Int)/'
change_definition 19 '26s/32 : Int/33 : Int/'
change_definition 19 '29s/65535/2/'
echo "Byte classification, mapped outputs, enum tails and call traces checked."

