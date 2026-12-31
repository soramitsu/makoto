#!/bin/sh
# Archive digests below come from independent source-identity exports.
# They bind both projection terms and the failing arm obligations.
set -eu
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-scalar-import.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
root=$work/view
body=$root/src/view.mkt
spec=$root/src/view.spec.mkt
wire=$work/proof
model=source-model-v47
issue=issue-model-selections-v47
check=source-model-selections-v47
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
modules = ["codes", "view"]
MANIFEST

codes=$root/src/codes.spec.mkt
impl=$root/src/codes.mkt
fixture() {
    echo 'pub const BAD: i64 = -6002;' > "$codes"
    echo '// Scalar constants.' > "$impl"
    cat > "$spec" <<MKT
use codes::BAD;
pub fn choose(value: usize) -> Result<usize, i64>
    ensures is_ok(result) ==> value > 0
    ensures is_err(result) ==> value == 0
    ensures $1;

example choose(0) == Err(BAD);
example choose(18) == Ok(18);
example choose(0) != Ok(1);
MKT
    cat > "$body" <<'MKT'
pub fn choose(value: usize) -> Result<usize, i64> {
    if value == 0 { return Err(BAD); }
    Ok(value)
}
MKT
}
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
    printf 'makoto-source-model/47 archive-coverage-v256 %s sha256:%s sha256:%s %s\n' \
        "$(cut -d' ' -f2 "$work/lock")" "$1" "$1" "$2" > "$work/pin"
}

exercise() {
    count=$2
    pin "$1" "$count"
    "$derive" source-model-candidate-v47 "$root" "$work/lock" > "$work/candidate"
    cmp "$work/pin" "$work/candidate"
    "$derive" "$model" "$root" "$work/pin" > "$work/report"
    grep -q "^total $count .* picked_arms $3 picked_examples ${4:-$3} .*open 0$" "$work/report"
    grep -Fxq "$count source model obligations verified, including 0 checked weakenings." "$work/report"
    "$derive" "$issue" "$root" "$work/pin" > "$wire"
    test "$(wc -l < "$wire")" -eq "$count"
    test "$(grep -c '"profile":"makoto-model-selection/47","method":[1-9][0-9]*}$' "$wire")" -eq "$count"
    test "$(grep -c '"method":1060}$' "$wire")" -eq "$3"
    test "$(grep -c '"method":1061}$' "$wire")" -eq "${4:-$3}"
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
    refuse 1 source-model-candidate-v47 "$root" "$work/changed"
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
    coverage "$work/claim" archive-coverage-v252 3 1
    coverage "$work/claim" archive-coverage-v256 0 0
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
    coverage "$work/edit" archive-coverage-v256 3 1
}
fixture 'is_err(result) ==> err_spec(result) == BAD'
exercise 1df3c5eb4a260d70aaaf466d4ff91134845776d01eceb46e8edd0755ac2a6a05 13 1
compare_builds
refuse 1 source-model-candidate-v45 "$root" "$work/lock"
refuse 1 source-model-selections-v45 "$root" "$work/pin" "$wire"
for method in 1061 1062 10600 01060 60; do
    sed "s/\"method\":1060}/\"method\":$method}/" "$wire" > "$work/bad"
    refuse 1 "$check" "$root" "$work/pin" "$work/bad" --build
done
reject_edit "$codes" 's/pub const/const/'
reject_edit "$codes" 's/i64/u32/;s/-6002/19/'
reject_edit "$codes" 's/-6002/-9223372036854775809/'
reject_edit "$codes" 's/-6002/19u64/'
reject_edit "$codes" 's/-6002/10 + 4/'
reject_edit "$spec" 's/use codes::BAD;/use other::BAD;/'
reject_edit "$spec" 's/use codes::BAD;/use codes::BAD; use codes::BAD;/'
reject_edit "$spec" 's/use codes::BAD;/use codes::BAD; pub const BAD: i64 = -6002;/'
reject_edit "$body" 's/Err(BAD)/let BAD: u8 = 19; return Err(BAD)/;s/return let/let/'
reject_edit "$spec" 's/err_spec(result)/err_spec(value)/'
one 'view::choose#s3.postcondition.3'
deny 's/\.v_Err _ => (1 : Int)/.v_Err _ => (0 : Int)/'
deny 's/\.v_Err p0 => p0/.v_Err p0 => (0 : Int)/'
deny 's/v_Err (p0 : Int)/v_Err (p0 : Bool)/'
deny 's/\.v_Err (-6002 : Int)/.v_Err (-6003 : Int)/'
# Changing only the constructor to Ok(-6002) contradicts both its
# unsigned payload bound and the implication's Err guard. Keep a
# legal Ok payload and exercise that arm under the matching guard.
deny 's/\.v_Err (-6002 : Int)/.v_Ok (7 : Int)/;s/) = (1 : Int)) → ((if/) = (0 : Int)) → ((if/'
deny 's/) = (-6002 : Int)/) = (-6003 : Int)/'
deny 's/_1_0 t1_0) else/_0_0 t1_0) else/'
deny 's/_1_0 t1_0) else/_1_0 x0_value) else/'
deny 's/(1 : Int) then/(0 : Int) then/'
deny 's/(Makoto.Seq.get /((1 : Int) + /'
deny 's/(h4 : t1_0 = /(h4 : x0_value = /'
one 'view::@example1#d.example.2'
deny 's/) = (-6002 : Int)/) = (-6003 : Int)/'
deny 's/\.v_Err p0 => p0/.v_Err p0 => (0 : Int)/'

# Replay on a changed source is forbidden even with the old pin.
# The independently exported false obligation stays open on a fresh pin.
sed 's/Err(BAD)/Err(-6003)/' "$body" > "$work/edit"
cp "$work/edit" "$body"
refuse 1 "$check" "$root" "$work/pin" "$wire" --build-checked
pin dc0632b1db04e61408155bc68dc60d8c67de2633f816d551fe509938dd188024 13
refuse 3 "$model" "$root" "$work/pin" --build
grep -Fxq 'open view::choose#s3.postcondition.3' "$work/err"

# An unproved use of the wrong arm must retain its well-formedness goal.
fixture 'is_ok(result) ==> err_spec(result) == BAD'
pin 06baec3be9d8a23b4779582b23ac10a857a71fbe8aa8241c2a7004bc7e2f3819 13
refuse 3 "$model" "$root" "$work/pin" --build-checked
grep -Fxq 'open view::choose#d.spec_wf.1' "$work/err"

fixture 'is_ok(result) ==> unwrap_spec(result) == value'
exercise e771289624412cd2f2b92092f9e2c6d0d33adc37a84f4de18ea879065fe1d331 13 1 0
one 'view::choose#s5.postcondition.3'
deny 's/\.v_Ok p0 => p0/.v_Ok p0 => (0 : Int)/'
deny 's/\.v_Ok x0_value/.v_Ok (0 : Int)/'
deny 's/) = x0_value)/) = (1 : Int))/'

fixture 'is_err(result) ==> err_spec(result) == BAD
    ensures is_ok(result) ==> unwrap_spec(result) == value'
exercise 7aca3be39b1bfc39105cc086e4d0d01b5db69cddfd9a18c37bc4739faffb8ddb 16 2
# With both projections the Ok example uses the guarded selector.
# The Ok-only fixture above is proved by the older outcomes rule.
one 'view::@example2#d.example.2'
deny 's/\.v_Ok p0 => p0/.v_Ok p0 => (0 : Int)/'
deny 's/) = (18 : Int)/) = (19 : Int)/'
compare_builds

fixture 'is_err(result) ==> err_spec(result) == BAD'
echo 'pub fn echo(input: usize) -> usize
    ensures result == input;' >> "$codes"
echo 'pub fn echo(input: usize) -> usize { input }' >> "$impl"
cat > "$body" <<'MKT'
use codes::echo;
pub fn choose(value: usize) -> Result<usize, i64> {
    if value == 0 { return Err(BAD); }
    let n: usize = echo(value);
    Ok(n)
}
MKT
exercise 20817a55d041fb542af1602c89c92e87a4bcd9b18c70360ed638ae5764ec9733 14 1
reject_edit "$body" 's/use codes::echo;/use codes::missing;/'
reject_edit "$body" 's/use codes::echo;/use codes::echo; use codes::echo;/'

fixture 'is_err(result) ==> err_spec(result) == BAD'
for file in "$codes" "$spec" "$body";do
    sed 's/i64/u8/g;s/-6002/255/g' "$file" > "$work/edit"
    cp "$work/edit" "$file"
done
exercise e8dbb2a191800efc74c6f23c3a98bb3a280b2461c5d55df358915b7c10f01462 13 1

fixture 'is_err(result) ==> err_spec(result) == BAD'
for file in "$codes" "$spec" "$body" "$root/Kamotsu.toml";do
    sed 's/codes/word/g;s/BAD/EXHAUSTED/g;s/choose/read/g;s/value/selector/g;s/-6002/-7227/g' "$file" > "$work/edit"
    cp "$work/edit" "$file"
done
mv "$codes" "$root/src/word.spec.mkt"
mv "$impl" "$root/src/word.mkt"
exercise 2cc88c0246d2ffec7b0077186e807b2465fcb6dae8ea70de67230dbf656d7fce 13 1
echo 'Checked scoped integer imports, guarded Result projections, and independent receiver, declaration and premise mutations.'
