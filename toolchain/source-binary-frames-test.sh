#!/bin/sh
# Match the independent 58-statement observer archive. Rebind every
# changed goal and the package hash when testing false propositions.
set -eu
export LC_ALL=C
test "$#" = 3
derive=$1
driver=$2
standard=$3
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-binary-frames.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
digest() {
    if command -v sha256sum >/dev/null 2>&1; then
        hash=$(sha256sum)
    else
        hash=$(shasum -a 256)
    fi
    printf '%s\n' "${hash%% *}"
}
reject() {
    expected=$1
    shift
    rc=0
    "$derive" "$@" > "$work/out" 2> "$work/err" || rc=$?
    if test "$rc" != "$expected" || test -s "$work/out"; then
        echo "Unexpected status or output for $1 ($rc)${case_name:+ in $case_name}" >&2
        cat "$work/err" >&2
        exit 1
    fi
}
pkg=$work/pkg
mkdir -p "$pkg/src"
cat > "$pkg/Kamotsu.toml" <<'TOML'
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
TOML
prepare() {
    "$driver" lock "$pkg" > "$work/lock"
    "$driver" locked "$pkg" "$work/lock" > "$work/input"
    "$driver" source "$pkg" | cmp - "$work/input"
    printf 'makoto-source-payload/2 %s sha256:%s sha256:%s 58\n' \
        "$(cut -d' ' -f2 "$work/lock")" "$(digest < "$work/input")" "$1" > "$work/expected"
}
check() {
    prepare "$1"
    "$derive" source-payload-candidate-v2 "$pkg" > "$work/pin"
    cmp "$work/expected" "$work/pin"
    "$derive" issue-payload-v2 "$pkg" "$work/pin" > "$work/wire"
    test "$(wc -l < "$work/wire")" -eq 58
    for method in 1303 1304 1305; do
        grep -q '"method":'"$method"'}' "$work/wire"
    done
    "$derive" source-payload-v2 "$pkg" "$work/pin" "$work/wire" > "$work/result"
    grep -Fx '58 declared source payload proofs independently replayed.' "$work/result" > /dev/null
    "$derive" evidence-lock-v1 payload-v2 "$work/pin" | cmp - "$work/lock"
    for mode in build build-checked; do
        "$derive" source-payload-v2 "$pkg" "$work/pin" "$work/wire" "--$mode" > "$work/built.c"
        "$driver" "$mode-locked" "$pkg" "$work/lock" > "$work/locked.c"
        test -s "$work/built.c"
        cmp "$work/locked.c" "$work/built.c"
        "${CC:-cc}" -std=c11 -O0 "$work/built.c" -o "$work/bin"
        "$work/bin" </dev/null
    done
    test "$(grep -c '^m_bool admitted=1;' "$work/built.c")" = 8
    "${CC:-cc}" -std=c11 -O0 -DMAKOTO_TEST -DMAKOTO_REQUIRE_ALL_EXAMPLES "$work/built.c" -o "$work/bin"
    "$work/bin" </dev/null
}
printf 'use std::binary_io::read_le;\nfn main() {}\n' > "$pkg/src/main.mkt"
check c1dac42efb8a19dc534909823eeac0b38478105f9ae37f5a428c943ccbcf5228
printf 'mod test;\nuse test::read_le;\nfn main() {}\n' > "$pkg/src/main.mkt"
source=$standard/binary_io.mkt
spec=$standard/binary_io.spec.mkt
cat "$source" > "$pkg/src/test.mkt"
sed '/match result/{s/Some(bytes)/Some(bundle)/;s/bytes.len()/bundle.len()/;}' "$spec" > "$pkg/src/test.spec.mkt"
check 0b8ba445843e176c7edc624f7026a5c1019fa8004937182e64974b030959d6e1
cat "$spec" > "$pkg/src/test.spec.mkt"
check 7fd150bacfabfd4c49a5fb39a6d86d1ce60926d12fb696c816e495f1dc07de0f

reject 3 source-payload-candidate-v1 "$pkg"
reject 1 source-payload-v1 "$pkg" "$work/pin" "$work/wire"
for edit in '$d' '1p' 's|selection/2|selection/1|' 's/"method":1303/"method":1304/' \
    's/"method":1304/"method":1305/' 's/"method":1305/"method":1303/' \
    's/"method":1305/"method":01305/' 's/"method":1303/"method":0/' \
    's/"method":1304/"method":99999/' 's/@example3#d.example.2/@example3#d.example.1/'; do
    sed "$edit" "$work/wire" > "$work/bad"
    if cmp -s "$work/wire" "$work/bad"; then exit 1; fi
    reject 1 source-payload-v2 "$pkg" "$work/pin" "$work/bad"
done
unproved() {
    sed "$1" "$spec" > "$pkg/src/test.spec.mkt"
    if cmp -s "$spec" "$pkg/src/test.spec.mkt"; then exit 1; fi
    prepare "$2"
    failure="test::@example$3#d.example.2"
    reject 3 source-payload-candidate-v2 "$pkg"
    grep -Fx "Cannot establish $failure" "$work/err" >/dev/null
    reject 3 issue-payload-v2 "$pkg" "$work/expected"
    grep -Fx "Cannot establish $failure" "$work/err" >/dev/null
    reject 1 source-payload-v2 "$pkg" "$work/pin" "$work/wire"
    base=$( { printf 'makoto.payload-selection.v2\000'; cat "$work/expected"; } | digest)
    awk -F'"' -v base="$base" -v failure="$failure" -v goal="$4" -v domain="${5:-}" '
        BEGIN { OFS = FS }
        $12 == failure { $8 = "sha256:" goal; found++ }
        domain != "" && $12 == "test::@example5#d.example.1" { $8 = "sha256:" domain; revised++ }
        { $4 = "sha256:" base; print }
        END { if (found != 1 || (domain != "" && revised != 1)) exit 1 }
    ' "$work/wire" > "$work/rebound"
    reject 1 source-payload-v2 "$pkg" "$work/expected" "$work/rebound"
    grep -Fx "Cannot replay $failure" "$work/err" >/dev/null
    reject 1 source-payload-v2 "$pkg" "$work/expected" "$work/rebound" --build-checked
    grep -Fx "Cannot replay $failure" "$work/err" >/dev/null
}
unproved '/write_frame(\[\]) forbids/s/forbids/admits/' \
    3536a2a87d12afc49faccc1e35b43595acc31be8b9155c2e27ed05d9fb6522b3 2 \
    6af49c1e8fd827cab0d5818d748637d7f3e50b50bc7c4993ea91473980d98494
unproved '/read_exact(0) admits/s/admits/forbids/' \
    ab2b263a54fdfb97b43f66b7dad0d4f9688fbf5fdbfb5258df702e80581174b0 3 \
    3ec7dd81df65219893a872d56bfcd8d039dd704dc6af5d34a01813cc81cb9439
unproved '/read_exact(3) forbids/s/forbids/admits/' \
    4d05a38a66522cd3a1d74230b9662dec9959fb005b8f9dd212bfdae1e6ade746 5 \
    8fe4b940cf6d95f326f274eaef934d997ccdb7b167c1868ad5ec0fe07a440c93
unproved '/read_exact(3) forbids/s/(3)/(2)/' \
    0bbf9afe072c4879b7ff554bdca620d8306178c5edd3200c7518ed1053e76011 5 \
    9080b5333dd7288a219dffe2aa52f0ac02bb2b3218883177a8ff248183aef523 \
    6509ed568bed9e2cf226b9116745de53a8a9c35730ecef3d7bc369e59180e8a0

# Length guards compare mathematical integers. The independent archives
# retain the literal value across suffixes. A narrow zero must not be
# substituted for the nonzero 128-bit guard.
guard() {
    sed "/ensures.*Some(())/s/data.len() > 0/data.len() > $1/" "$spec" > "$pkg/src/test.spec.mkt"
    if cmp -s "$pkg/src/test.spec.mkt" "$spec"; then exit 1; fi
    prepare "$2"
    "$derive" source-payload-candidate-v2 "$pkg" > "$work/typed"
    cmp "$work/typed" "$work/expected"
    "$derive" issue-payload-v2 "$pkg" "$work/typed" > "$work/fresh"
    "$derive" source-payload-v2 "$pkg" "$work/typed" "$work/fresh" > "$work/result"
    grep -Fx '58 declared source payload proofs independently replayed.' "$work/result" > /dev/null
    reject 1 source-payload-v2 "$pkg" "$work/typed" "$work/wire"
}
for literal in 0u8 0u32 0i64; do
    guard "$literal" 7fd150bacfabfd4c49a5fb39a6d86d1ce60926d12fb696c816e495f1dc07de0f
done
for literal in 1u128 1i128; do
    guard "$literal" 5a337045dc8939dc37125aeec1aa7219a7bef1a3f7af92287b8129ccd9fbd91e
done
refused=0
refuse() {
    case_name=$1
    sed "$2" "$source" > "$pkg/src/test.mkt"
    sed "$3" "$spec" > "$pkg/src/test.spec.mkt"
    if cmp -s "$source" "$pkg/src/test.mkt" && cmp -s "$spec" "$pkg/src/test.spec.mkt"; then
        echo "Unchanged source in $1" >&2
        exit 1
    fi
    reject 1 source-payload-candidate-v2 "$pkg"
    refused=$((refused + 1))
    unset case_name
}
refuse missing_unit 's/^    Some(())$/    Some()/' ''
refuse integer_unit 's/^    Some(())$/    Some(0)/' ''
refuse extra_unit 's/^    Some(())$/    Some((),())/' ''
refuse unit_payload '' 's/Option<()>/Option<(u8)>/'
refuse declared_integer '' '/ensures.*Some(())/s/Some(())/Some(0)/'
refuse example_integer '' '/^example write_frame(.*forbids/s/Some(())/Some(0)/'
refuse example_byte '' '/^example read_exact(3)/s/1,2/1,256/'
refuse bad_selector 's/let byte = read_byte()?/let byte = read_byte(1)?/' ''
refuse twice 's/let byte = read_byte()?/let byte = read_byte()??/' ''
refuse omitted 's/let byte = read_byte()?/let byte = read_byte()/' ''
refuse existing 's/let byte = read_byte()?/let length = read_byte()?/' ''
refuse different 's/let byte = read_byte()?/let byte = incoming()?/' ''
refuse width_integer '' '/^example write_frame(.*forbids/s/Some(())/Some(0u8)/'
refuse missing_none 's/^    Some(())$/    None(())/' ''
refuse empty_type '' 's/Option<()>/Option<>/'
refuse unit_array '' 's/Option<()>/Option<[();1]>/'
refuse unit_loan '' 's/Option<()>/Option<\&()>/'
# Guard the option-specific declaration reader against fallback to
# arithmetic and byte-array syntax, even with a valid length premise.
refuse unit_list '' '/ensures.*Some(())/s/result == Some(())/result.len() == 0/'
refuse unit_add '' '/ensures.*Some(())/s/result == Some(())/result + 1 == 2/'
refuse unit_zero '' '/ensures.*Some(())/s/result == Some(())/result == 0/'
refuse unit_false '' '/ensures.*Some(())/s/result == Some(())/result == false/'
refuse unit_nonunit '' '/ensures.*Some(())/s/result == Some(())/result == Some((0))/'
refuse unit_domain '' '/ensures.*Some(())/s/result == Some(())/result == data/'
refuse match_binder '' '/match result/s/bytes.len()/foo.len()/'
refuse domain_wrong '' '/^example read_exact(3)/s/(3)/(3u32)/'
refuse element_wrong '' '/^example read_exact(3)/s/\[1,2\]/[1u32,2u32]/'
refuse unit_signature 's/Option<()>/Option<u8>/' ''
# Check the original sequence binder and the guard's operand type.
refuse guard_slice '' '/ensures.*Some(())/s/data.len()/result.len()/'
refuse guard_unknown '' '/ensures.*Some(())/s/data.len()/missing.len()/'
for overflow in 256u8 4294967296u32 128i8 32768i16 2147483648i32 9223372036854775808i64 \
    170141183460469231731687303715884105728i128 340282366920938463463374607431768211456u128; do
    refuse "$overflow" '' "/ensures.*Some(())/s/data.len() > 0/data.len() > $overflow/"
done
refuse guard_other '' '/ensures.*Some(())/s/result == Some(())/data == Some(())/'
refuse invalid_none '' '/ensures.*None/s/None/None(())/'
refuse nested_unit '' '/ensures.*Some(())/s/Some(())/Some(Some(()))/'
refuse condition_ordinal '' '/ensures.*Some(())/s/result ==/result >/'
refuse comma '' '/ensures.*Some(())/s/Some(())/Some((),())/'
refuse trailing '' '/ensures.*Some(())/s/Some(())/Some(()) data/'
refuse wrong_length '' '/match result/s/== length/== data/'
refuse octet '' '/^example read_exact(3)/s/1,2/1,2i32/'
refuse absent '' '/^example read_exact(0) admits/s/Some(\[\])/None(())/'
test "$refused" -eq 46
# Exercise the actual I/O and short-read path separately from closed proposals.
rm "$pkg/src/test.mkt" "$pkg/src/test.spec.mkt"
cat > "$pkg/src/main.mkt" <<'MKT'
use std::binary_io::read_exact;
use std::binary_io::write_frame;
fn transmit() -> Option<()> uses io,alloc {
    let data = read_exact(3)?;
    write_frame(&data)?;
    Some(())
}
fn main() -> u8 uses io,alloc {
    if write_frame(b"") != None { return 4; }
    if transmit() == None { return 5; }
    0
}
MKT
"$driver" lock "$pkg" > "$work/lock"
printf '\000\012\377Z' > "$work/full"
printf '\000\012' > "$work/short"
printf '3\n\000\012\377\n' > "$work/frame"
for mode in build-locked build-checked-locked; do
    "$driver" "$mode" "$pkg" "$work/lock" > "$work/io.c"
    "${CC:-cc}" -std=c11 -O0 "$work/io.c" -o "$work/io"
    "$work/io" < "$work/full" > "$work/bytes"
    cmp "$work/frame" "$work/bytes"
    rc=0
    "$work/io" < "$work/short" > "$work/bytes" || rc=$?
    test "$rc" = 5
    test ! -s "$work/bytes"
done
echo "Replayed 58 frame proofs on each of three packages and five typed length guards. Matched six locked builds and eight examples per package. Checked binary framing and short reads in both modes. Rejected $refused invalid or unsupported sources, stale proofs, edited evidence and four rebound false propositions."
