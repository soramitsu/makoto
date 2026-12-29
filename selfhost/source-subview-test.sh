#!/bin/sh
# Pins bind independent ordinary-source exports, including calls and both slice bounds.
set -eu
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-subview.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
root=$work/view
body=$root/src/view.mkt
spec=$root/src/view.spec.mkt
wire=$work/proof
model=source-model-v49
issue=issue-model-selections-v49
check=source-model-selections-v49
mkdir -p "$root/src"
cat > "$root/Kamotsu.toml" <<'MANIFEST'
[package]
name = "view"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[verification]
memory_safety = "required"
arithmetic_safety = "required"
functional_correctness = "required"
concurrency_safety = "required"
verified_dependencies = true
verified_codegen = false
allow_unproven_assumptions = false

[library]
modules = ["view"]
MANIFEST
refuse() {
    expected=$1
    shift
    code=0
    "$derive" "$@" > "$work/out" 2> "$work/err" || code=$?
    if [ "$code" != "$expected" ] || [ -s "$work/out" ]; then
        echo "Expected refusal $expected, got $code for $*" >&2
        head -5 "$work/err" >&2
        exit 1
    fi
}

pin() {
    "$driver" lock "$root" > "$work/lock"
    printf 'makoto-source-model/49 archive-coverage-v260 %s sha256:%s sha256:%s %s\n' \
        "$(cut -d' ' -f2 "$work/lock")" "$1" "$1" "$2" > "$work/pin"
}

exercise() {
    count=$2
    pin "$1" "$count"
    "$derive" source-model-candidate-v49 "$root" "$work/lock" > "$work/candidate"
    cmp "$work/pin" "$work/candidate"
    "$derive" "$model" "$root" "$work/pin" > "$work/report"
    grep -q "^total $count .* picked_lengths $3 .*open 0$" "$work/report"
    grep -Fxq "$count source model obligations verified, including 0 checked weakenings." "$work/report"
    "$derive" "$issue" "$root" "$work/pin" > "$wire"
    test "$(wc -l < "$wire")" -eq "$count"
    test "$(grep -c '"profile":"makoto-model-selection/49","method":[1-9][0-9]*}$' "$wire")" -eq "$count"
    test "$(grep -c '"method":1080}$' "$wire")" -eq "$3"
    awk -F '"' '$8 != $16 {exit 1}' "$wire"
    "$derive" "$check" "$root" "$work/pin" "$wire" > "$work/verified"
}

# Compare generated code against the ordinary locked builder.
compare_builds() {
    for action in build build-checked; do
        "$derive" "$check" "$root" "$work/pin" "$wire" "--$action" > "$work/model.c"
        "$driver" "$action-locked" "$root" "$work/lock" > "$work/direct.c"
        cmp "$work/model.c" "$work/direct.c"
    done
}

reject_edit() {
    sed "$2" "$1" > "$work/edit"
    if cmp -s "$1" "$work/edit"; then exit 1; fi
    cp "$1" "$work/old"
    cp "$work/edit" "$1"
    "$driver" lock "$root" > "$work/changed"
    refuse 1 source-model-candidate-v49 "$root" "$work/changed"
    cp "$work/old" "$1"
}

# Re-pin a single original statement and each independent mutation.
one() {
    "$derive" export-model-v1 "$root" "$work/pin" --ordinary > "$work/export"
    tr '\000' '\037' < "$work/export" | awk -v goal="$1" '
        BEGIN { RS = "\037" }
        NR == 1 { printf "%s\037", $0; next }
        NR % 2 == 0 { key = $0; next }
        key == goal { printf "%s\037%s\037", key, $0; hits++ }
        END { if (hits != 1) exit 1 }
    ' > "$work/claim"
    coverage "$work/claim" archive-coverage-v258 3 1
    coverage "$work/claim" archive-coverage-v260 0 0
}
coverage() {
    tr '\037' '\000' < "$1" > "$work/test"
    if command -v sha256sum >/dev/null 2>&1; then
        hash=$(sha256sum < "$work/test")
    else
        hash=$(shasum -a 256 < "$work/test")
    fi
    code=0
    "$derive" "$2" "$work/test" "$(echo "$hash" | cut -d' ' -f1)" > "$work/case" || code=$?
    test "$code" = "$3"
    grep -q "^total 1 .* open $4$" "$work/case"
}
deny() {
    sed "$1" "$work/claim" > "$work/edit"
    if cmp -s "$work/claim" "$work/edit"; then exit 1; fi
    coverage "$work/edit" archive-coverage-v260 3 1
}
cat > "$spec" <<'MKT'
pub fn measure(data: &mut [u8]) -> Result<usize, u8>
    ensures is_ok(result)
    ensures is_ok(result) ==> unwrap_spec(result) == data.len();
MKT
cat > "$body" <<'MKT'
pub fn measure(data: &mut [u8]) -> Result<usize, u8> {
    let len = data.len();
    Ok(len)
}
MKT
exercise 425351e42692b9319792f936d127db41a08a75e8679071759523dae4e232b854 3 1
compare_builds
refuse 1 source-model-candidate-v48 "$root" "$work/lock"
refuse 1 source-model-selections-v48 "$root" "$work/pin" "$wire"
for method in 1060 1081 10800 01080 80; do
    sed "s/\"method\":1080}/\"method\":$method}/" "$wire" > "$work/bad"
    refuse 1 "$check" "$root" "$work/pin" "$work/bad" --build
done
one 'view::measure#s2.postcondition.2'
deny 's/\.v_Ok p0 => p0/.v_Ok p0 => (0 : Int)/'
deny 's/\.v_Ok _ => (0 : Int)/.v_Ok _ => (1 : Int)/'
deny 's/\.v_Ok x0_len/.v_Ok (0 : Int)/'
deny 's/_0_0 t0_0) else/_1_0 t0_0) else/'
deny 's/x0_len = (Makoto.Seq.len x0_data)/x0_len = (1 : Int)/'
deny 's/x0_len = (Makoto.Seq.len x0_data)/x0_len = (Makoto.Seq.len x1_data)/'
deny 's/x0_len = (Makoto.Seq.len x0_data)/x0_len < (Makoto.Seq.len x0_data)/'
deny 's/else (0 : Int))) = (Makoto.Seq.len x0_data)/else (0 : Int))) = (0 : Int)/'

fixture() {
    cat > "$spec" <<MKT
pub fn write(data: &mut [u8], lo: usize, hi: usize) -> usize
    requires $1
    ensures result == $2;
MKT
    cat > "$body" <<MKT
fn touch(bytes: &mut [u8]) -> usize
    requires 0 < bytes.len()
    ensures result == 1
{
    bytes[0] = 7;
    1
}
pub fn write(data: &mut [u8], lo: usize, hi: usize) -> usize {
    let n: usize = touch(&mut data[$3]);
    n
}
MKT
}
fixture 'lo < hi && hi <= data.len()' 1 'lo..hi'
exercise 849cfdda608f651398235ebc93b846f1bab77579ef3cb117833ee729f098a6da 6 0
compare_builds
refuse 1 source-model-candidate-v48 "$root" "$work/lock"
reject_edit "$body" 's/&mut data\[/\&data[/'
reject_edit "$body" 's/data\[lo\.\.hi\]/data[lo..data.len()]/'
reject_edit "$body" 's/data\[lo\.\.hi\]/data[lo..=hi]/'
reject_edit "$body" 's/data\[lo\.\.hi\]/other[lo..hi]/'
reject_edit "$body" 's/data: &mut \[u8\]/data: \&[u8]/'
reject_edit "$body" 's/bytes: &mut \[u8\]/bytes: \&mut [u16]/'

# Invoke the call with an empty subview allowed, omit the upper bound,
# or alter the promised result. Each independent ordinary goal stays open.
fixture 'lo <= hi && hi <= data.len()' 1 'lo..hi'
refuse 1 "$check" "$root" "$work/pin" "$wire" --build
pin 3f90e9b8943186c38ab768029166d1c38bcc21b946d46c4716ce69dd54f5910f 6
refuse 3 "$model" "$root" "$work/pin" --build
grep -Fxq 'open view::write#s1.precondition.1' "$work/err"
fixture 'lo < hi' 1 'lo..hi'
pin 02f51f3630ff6c93cfcbf096ea1a6f0e165ceb36b909a73e539a6fd286b7e91d 6
refuse 3 "$model" "$root" "$work/pin" --build-checked
grep -Fxq 'open view::write#s0.bounds.2' "$work/err"
fixture 'lo < hi && hi <= data.len()' 2 'lo..hi'
pin b6c33671a2138db9a482e59abd755259a786987b08076e71f6023f37b89423e6 6
refuse 3 "$model" "$root" "$work/pin" --build
grep -Fxq 'open view::write#s3.postcondition.1' "$work/err"

fixture '0 < hi && hi <= data.len()' 1 '0..hi'
exercise 726faf69d906a1f7533d2e66ffa3ec342441fec31095c8b48c8643709b375564 6 0
fixture 'hi <= data.len() && 2 <= data.len() - hi' 1 '0..(hi + 2)'
exercise 506bbf44ae6ff3157cfde2e0670eccaf6c4c5d181df1a017d2615294c162a93d 7 0
echo 'Checked mutable byte subviews, integer length projections, independent inventories, altered sources and wrong evidence.'
