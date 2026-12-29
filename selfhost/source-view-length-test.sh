#!/bin/sh
# Pins bind independent ordinary-source exports, including the call entry and writeback lengths.
set -eu
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-view-length.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
root=$work/view
body=$root/src/view.mkt
spec=$root/src/view.spec.mkt
wire=$work/proof
model=source-model-v54
issue=issue-model-selections-v54
check=source-model-selections-v54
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
    printf 'makoto-source-model/54 archive-coverage-v270 %s sha256:%s sha256:%s %s\n' \
        "$(cut -d' ' -f2 "$work/lock")" "$1" "$1" "$2" > "$work/pin"
}

exercise() {
    count=$2
    pin "$1" "$count"
    "$derive" source-model-candidate-v54 "$root" "$work/lock" > "$work/candidate"
    cmp "$work/pin" "$work/candidate"
    "$derive" "$model" "$root" "$work/pin" > "$work/report"
    grep -Fxq "$count source model obligations verified, including 0 checked weakenings." "$work/report"
    "$derive" "$issue" "$root" "$work/pin" > "$wire"
    test "$(wc -l < "$wire")" -eq "$count"
    test "$(grep -c '"profile":"makoto-model-selection/54","method":[1-9][0-9]*}$' "$wire")" -eq "$count"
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
    refuse 1 source-model-candidate-v54 "$root" "$work/changed"
    cp "$work/old" "$1"
}

fixture() {
    cat > "$spec" <<MKT
pub fn write(data: &mut [u8]) -> usize
    requires $1
    ensures $2
    ensures result == 1;
MKT
    cat > "$body" <<MKT
fn fill(out: &mut [u8]) -> usize
    requires 0 < out.len()
    ensures $3
    ensures result == 1
{
    out[0] = 7;
    1
}
pub fn write(data: &mut [u8]) -> usize {
    $4
    let n: usize = fill($5);
    n
}
MKT
}

pre='0 < data.len()'
post='data@.len() == old(data)@.len()'
ensures='out@.len() == old(out)@.len()'
fixture "$pre" "$post" "$ensures" '' '&mut data'
exercise 826b514255fbc130a4bfda30b3d68938984b907e976affee90f278cdee224339 6
compare_builds
refuse 1 source-model-candidate-v53 "$root" "$work/lock"
refuse 1 source-model-selections-v53 "$root" "$work/pin" "$wire"
sed '1s@"profile":"makoto-model-selection/54"@"profile":"makoto-model-selection/53"@' "$wire" > "$work/bad"
if cmp -s "$wire" "$work/bad"; then exit 1; fi
refuse 1 "$check" "$root" "$work/pin" "$work/bad" --build
sed '$d' "$wire" > "$work/bad"
refuse 1 "$check" "$root" "$work/pin" "$work/bad" --build-checked

reject_edit "$spec" 's/old(data)@/old(other)@/'
reject_edit "$body" 's/old(out)@/old(out.len())@/'
reject_edit "$body" 's/old(out)@/old(out)@@/'
reject_edit "$body" 's/out@\.len()/out@.len(0)/'
reject_edit "$body" 's/out@\.len()/other@.len()/'
reject_edit "$body" 's/out@\.len()/out@@.len()/'

# The receiver may have changed earlier in the caller. The old term
# in the callee names the value on entry to the call.
fixture "$pre" "$post" "$ensures" 'data[0] = 15;' '&mut data'
exercise a742b99f15dec6c82d73e60ea382fef8639792ff2a028eaec4490a611921e5b9 7
fixture "$pre" 'old(data)@.len() == data@.len()' 'old(out)@.len() == out@.len()' '' '&mut data'
exercise 1d89cc2105e32df8caf427554a54564c7571793ab2b8daab1580d2635218c079 6
fixture "$pre" "$post" "$ensures" '' '&mut data[0..1]'
exercise c711003ac21adba5cc2cd99a5ff4ccfad7048aa66be044c43bde4fbbe9578f39 8
compare_builds

# Recompute the source identity for each independently archived false
# claim. Both caller and callee postconditions remain obligations.
fixture "$pre" 'data@.len() != old(data)@.len()' "$ensures" '' '&mut data'
refuse 1 "$check" "$root" "$work/pin" "$wire" --build
pin 1e3e5660a9606076d135cd050fef4989855537ef5ad907c6de906c53cfd75463 6
refuse 3 "$model" "$root" "$work/pin" --build
grep -Fxq 'open view::write#s2.postcondition.1' "$work/err"
fixture "$pre" "$post" 'out@.len() != old(out)@.len()' '' '&mut data'
pin acf185c7d0bc2a61c67490780ff630e8bf7daec1a39fb4f14d93a1e0d7f72a9d 6
refuse 3 "$model" "$root" "$work/pin" --build-checked
grep -Fxq 'open view::fill#s2.postcondition.1' "$work/err"
fixture '0 <= data.len()' "$post" "$ensures" '' '&mut data'
pin 71c5cf028a9f315cebc19f6e8365b273e1522e44167977e180a887c0b01e84fe 6
refuse 3 "$model" "$root" "$work/pin" --build
grep -Fxq 'open view::write#s0.precondition.1' "$work/err"
# A projected Result payload consumes a pattern binder before the
# quantified index. These independent ordinary exports name it b2_i.
cat > "$spec" <<'MKT'
pub fn size(data: &[u8], n: usize) -> Result<usize, i64>
    ensures is_ok(result) ==> unwrap_spec(result) == n
    ensures is_err(result) ==> err_spec(result) == -5
    ensures forall |i in 0..data@.len()| data[i] == data[i];
MKT
cat > "$body" <<'MKT'
pub fn size(data: &[u8], n: usize) -> Result<usize, i64> {
    if data.len() == 0 { return Err(-5); }
    Ok(n)
}
MKT
exercise 059f5ee64a15a63058aa0c2377d00f6dbb163d87c062e51015e32f8772a12331 10
"$derive" export-model-v1 "$root" "$work/pin" --ordinary > "$work/export"
tr '\000' '\n' < "$work/export" | grep -Fq '(b2_i : Int)'
compare_builds
cp "$spec" "$work/original"
sed 's/data\[i\] == data\[i\]/data[i] != data[i]/' "$work/original" > "$spec"
refuse 1 "$check" "$root" "$work/pin" "$wire" --build
pin b36a7dbc36e2bfc91ae0e7cb5f4a8fd24c66b7e6a8728181e845222eabdef66b 10
refuse 3 "$model" "$root" "$work/pin" --build-checked
grep -Fxq 'open view::size#s6.postcondition.3' "$work/err"
sed 's/is_err(result)/is_ok(result)/' "$work/original" > "$spec"
pin 9fe363a55af67864666593405e1882517fbd244c1b52373a5c7ce5969155116f 10
refuse 3 "$model" "$root" "$work/pin" --build
grep -Fxq 'open view::size#d.spec_wf.2' "$work/err"
grep -Fxq 'open view::size#s6.postcondition.2' "$work/err"
echo 'Checked byte view lengths at caller, callee and subview boundaries, including changed receivers, claims and evidence.'
