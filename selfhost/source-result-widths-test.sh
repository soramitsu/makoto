#!/bin/sh
# Archive digests below come from independent source-identity exports.
# They cover the declaration order and both guarded payload domains.
set -eu
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-result-widths.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
root=$work/view
body=$root/src/view.mkt
spec=$root/src/view.spec.mkt
wire=$work/proof
model=source-model-v43
issue=issue-model-selections-v43
check=source-model-selections-v43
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

fixture() {
    left=$1
    right=$2
    lo=$3
    hi=$4
    cat > "$spec" <<MKT
pub fn choose(value: $left) -> Result<$left, $right>
    ensures is_ok(result) ==> value > 0
    ensures is_err(result) ==> value == 0;

example choose(0) == Err($lo);
example choose($hi) == Ok($hi);
example choose(0) != Ok(1);
MKT
    cat > "$body" <<MKT
pub fn choose(value: $left) -> Result<$left, $right> {
    if value == 0 { return Err($lo); }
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
    printf 'makoto-source-model/43 archive-coverage-v248 %s sha256:%s sha256:%s %s\n' \
        "$(cut -d' ' -f2 "$work/lock")" "$1" "$1" "$2" > "$work/pin"
}

exercise() {
    count=$2
    pin "$1" "$count"
    "$derive" source-model-candidate-v43 "$root" "$work/lock" > "$work/candidate"
    cmp "$work/pin" "$work/candidate"
    "$derive" "$model" "$root" "$work/pin" > "$work/report"
    grep -q "^total $count .* error_payloads $3 .*open 0$" "$work/report"
    grep -Fxq "$count source model obligations verified, including 0 checked weakenings." "$work/report"
    "$derive" "$issue" "$root" "$work/pin" > "$wire"
    test "$(wc -l < "$wire")" -eq "$count"
    test "$(grep -c '"profile":"makoto-model-selection/43","method":[1-9][0-9]*}$' "$wire")" -eq "$count"
    test "$(grep -c '"method":1020}$' "$wire")" -eq "$3"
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
    sed "$1" "$body" > "$work/body"
    if cmp -s "$body" "$work/body"; then exit 1; fi
    cp "$body" "$work/keep"
    cp "$work/body" "$body"
    "$driver" lock "$root" > "$work/changed"
    refuse 1 source-model-candidate-v43 "$root" "$work/changed"
    cp "$work/keep" "$body"
}

fixture u32 u8 19 77
exercise 05a3cbb0ffcbbbe5b9b75551740cfdafe6c4c2a176636a19b602cf6aa759c9a6 10 1

# Re-pin the single checked domain claim after each edit. Alter the
# tag and field definitions independently from the active arm bounds.
"$derive" export-model-v1 "$root" "$work/pin" --ordinary > "$work/export"
tr '\000' '\037' < "$work/export" | awk '
    BEGIN { RS = "\037" }
    NR == 1 { printf "%s\037", $0; next }
    NR % 2 == 0 { key = $0; next }
    key == "view::@example1#d.example.1" { printf "%s\037%s\037", key, $0; hits++ }
    END { if (hits != 1) exit 1 }
' > "$work/claim"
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
alter() {
    sed "$1" "$work/claim" > "$work/edit"
    if cmp -s "$work/claim" "$work/edit"; then exit 1; fi
    coverage "$work/edit" archive-coverage-v248 3 1
}
coverage "$work/claim" archive-coverage-v244 3 1
coverage "$work/claim" archive-coverage-v248 0 0
grep -q ' error_payloads 1 ' "$work/case"
alter 's/\.v_Err _ => (1 : Int)/.v_Err _ => (0 : Int)/'
alter 's/\.v_Err p0 => p0/.v_Err p0 => (0 : Int)/'
alter 's/v_Err (p0 : Int)/v_Err (p0 : Bool)/'
alter 's/(255 : Int)/(18 : Int)/g'
alter 's/\.v_Err (19 : Int)/.v_Err (256 : Int)/g'
alter 's/\.v_Err (19 : Int)/.v_Err (-1 : Int)/g'
alter 's/\.v_Err (19 : Int)/.v_Err (019 : Int)/g'
refuse 1 source-model-candidate-v41 "$root" "$work/lock"
refuse 1 source-model-selections-v41 "$root" "$work/pin" "$wire"
compare_builds
for method in 1021 10200 01020 20; do
    sed "s/\"method\":1020}/\"method\":$method}/" "$wire" > "$work/bad"
    refuse 1 "$check" "$root" "$work/pin" "$work/bad" --build-checked
done
reject_edit 's/Err(19)/Err(256)/'
reject_edit 's/Err(19)/Err(19u16)/'
reject_edit 's/Ok(value)/Ok(4294967296)/'

# Keep the pin, then recompute it for an independently exported false
# example. Neither stale evidence nor a changed binding proves it.
cp "$work/pin" "$work/good"
sed 's/Err(19)/Ok(123)/' "$spec" > "$work/edited"
cp "$work/edited" "$spec"
refuse 1 "$check" "$root" "$work/good" "$wire" --build
pin bbb7884818b34514dce6bf0a77d1457f9ba7350846c17db480a0e60cebfb5bca 10
refuse 3 "$model" "$root" "$work/pin" --build-checked
grep -Fxq 'open view::@example1#d.example.2' "$work/err"

fixture usize i64 -6002 18
exercise 7316bccb2e80188a872457e59946ec791d6e6b768cb108a73f581e70caebec26 10 1
compare_builds
reject_edit 's/Err(-6002)/Err(-9223372036854775809)/'
reject_edit 's/Err(-6002)/Err(19u64)/'
reject_edit 's/Ok(value)/Ok(1u64)/'

fixture u16 u8 254 65535
exercise c4b763743228ada61ede7bdeb26c316bf963ebe9bd834a2c7a5ebc0c57de7ed0 10 1
fixture u8 u16 65535 255
exercise bf83ab27bb2a08b628d374b5e16eff06f1e9be602152c4513eb81e69ba6d40bd 10 1
fixture u8 u8 0 7
exercise fade23ad5c7ffadae9305f5323961026e90e53260dd7ccee0908e39f5a1c466a 10 1
fixture u64 usize 12 50
exercise bd92a623bc01c75d66a89e9391f9a2a61796e5394fdc153dc3f8a79a37a742d2 10 1
fixture u64 u8 255 18446744073709551615
exercise f43cbb323189efd6e46e72305534488fedbb26780d7b490fa438ab51c7def475 10 1
reject_edit 's/Ok(value)/Ok(1usize)/'
reject_edit 's/Ok(value)/let n: usize = 1; Ok(n)/'

# Distinct declarations even though usize and u64 both lower to Int.
for file in "$spec" "$body"; do
    sed 's/choose/other/g;s/u64/usize/g;s/18446744073709551615/43/g' "$file" > "$work/second"
    echo >> "$file"
    cat "$work/second" >> "$file"
done
exercise 8f9db79d8dd29d34b09b61f459fbae22d07a30c4d79c0872e2b30a847ebfacaa 20 2
echo 'Checked both Result arm domains, replayed integer error selections, and rejected wrong widths, signs, bindings and method codes.'
