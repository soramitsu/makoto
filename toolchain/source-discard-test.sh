#!/bin/sh
# Pins bind independent ordinary-source exports, including the call result and writeback for a discarded scalar.
set -eu
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-discard.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
root=$work/view
body=$root/src/view.mkt
spec=$root/src/view.spec.mkt
wire=$work/proof
model=source-model-v60
issue=issue-model-selections-v60
check=source-model-selections-v60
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
    printf 'makoto-source-model/60 archive-coverage-v282 %s sha256:%s sha256:%s %s\n' \
        "$(cut -d' ' -f2 "$work/lock")" "$1" "$1" "$2" > "$work/pin"
}

exercise() {
    count=$2
    pin "$1" "$count"
    "$derive" source-model-candidate-v60 "$root" "$work/lock" > "$work/candidate"
    cmp "$work/pin" "$work/candidate"
    "$derive" "$model" "$root" "$work/pin" > "$work/report"
    grep -Fxq "$count source model obligations verified, including 0 checked weakenings." "$work/report"
    "$derive" "$issue" "$root" "$work/pin" > "$wire"
    test "$(wc -l < "$wire")" -eq "$count"
    test "$(grep -c '"profile":"makoto-model-selection/60","method":[1-9][0-9]*}$' "$wire")" -eq "$count"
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
    refuse 1 source-model-candidate-v60 "$root" "$work/changed"
    cp "$work/old" "$1"
}

fixture() {
    pre='i < data.len()'
    post='data[i] == 7'
    inner='out[j] == 7'
    put='out[j] = 7;'
    code='let _ = touch(&mut data, i);'
    ret=' -> usize'
    value='j'
    case "$1" in
        weak) pre='i <= data.len()';post='result == data.len()';;
        wrong) post='data[i] == 8';;
        call) code='touch(&mut data, i);';;
        edit) put='out[j] = 8;';;
        same) code='let _ = touch(&mut data, i);
    let _ = touch(&mut data, i);';;
        bool) ret=' -> bool';value='true';;
        signed) ret=' -> i64';value='-7';;
        unit) ret='';value='';;
        sub) pre='0 < data.len()';post='result == data.len()';code='let _ = touch(&mut data[0..1], 0);';;
        skip) pre='0 < data.len()';post='result == data.len()';code='if i < data.len() { let _ = touch(&mut data, i); }';;
    esac
    cat > "$spec" <<MKT
pub fn write(data: &mut [u8], i: usize) -> usize
    requires $pre
    ensures $post
    ensures result == data.len();
MKT
    cat > "$body" <<MKT
fn touch(out: &mut [u8], j: usize)$ret
    requires j < out.len()
    ensures $inner
{
    $put
    $value
}
pub fn write(data: &mut [u8], i: usize) -> usize {
    $code
    data.len()
}
MKT
}

# The wildcard and the ordinary call have identical Core statements.
# Their source locks and selection receipts must still differ.
fixture call
exercise d5512b5424edaaec670a5d2337db6acdc1bc73deb6f05bd2bced77fa755905e9 7
cp "$wire" "$work/call"
fixture plain
refuse 1 "$check" "$root" "$work/pin" "$wire" --build
exercise d5512b5424edaaec670a5d2337db6acdc1bc73deb6f05bd2bced77fa755905e9 7
refuse 1 "$check" "$root" "$work/pin" "$work/call" --build-checked
compare_builds
refuse 1 source-model-candidate-v59 "$root" "$work/lock"
refuse 1 source-model-selections-v59 "$root" "$work/pin" "$wire"
sed '1s@"profile":"makoto-model-selection/60"@"profile":"makoto-model-selection/59"@' "$wire" > "$work/bad"
if cmp -s "$wire" "$work/bad"; then exit 1; fi
refuse 1 "$check" "$root" "$work/pin" "$work/bad" --build
sed '$d' "$wire" > "$work/bad"
refuse 1 "$check" "$root" "$work/pin" "$work/bad" --build-checked
reject_edit "$body" 's/let _ =/let mut _ =/'
reject_edit "$body" 's/let _ =/let _: usize =/'
reject_edit "$body" 's/let _ = touch(.*);/let _ = 7;/'
reject_edit "$body" 's/let _ = touch/let _ = unknown/'
reject_edit "$body" 's/let _ = touch(.*);/let _ = touch(\&mut data, i) + 1;/'
reject_edit "$body" 's/touch(\&mut data, i)/touch(\&data, i)/'

fixture weak
refuse 1 "$check" "$root" "$work/pin" "$wire" --build
pin 06e2b4f0ad8dedbf262254b2a0e30266c0e0ee6389e10d9532a443aebfce8221 6
refuse 3 "$model" "$root" "$work/pin" --build-checked
grep -Fxq 'open view::write#s0.precondition.1' "$work/err"
fixture edit
pin 4bf5aa08fdb6161f0111a2a4437f5e8b0e10e772bc51097e7a13c7ae8edc4e19 7
refuse 3 "$model" "$root" "$work/pin" --build
grep -Fxq 'open view::touch#s2.postcondition.1' "$work/err"
fixture wrong
pin 473c584fab6bb1d89e441b2e3b9ffbf026b2592d2603e7cdac636ae4ed3129f0 7
refuse 3 "$model" "$root" "$work/pin" --build
grep -Fxq 'open view::write#s2.postcondition.1' "$work/err"

fixture same
exercise 10dd7e251e69edbd3e47287cc445926ef81e525a617fd39e393b3620d6b15b53 8
compare_builds
fixture bool
exercise ee7be755e57c3a03f11591c260c4294db3e18df09f789270cbe365381e59d650 7
fixture signed
exercise 5a6144c5db5665f44d6158bc4bccc16452d9b4950ca6f6129cc22fb64fc1b5e3 7
fixture unit
exercise b825a7f8ba2726827c37414e0e1290c0382011e55b754171ef3a4f546e4964fc 7
fixture sub
exercise b0acad808e47dc48c64c09a2f3a768d780940251cbfef972798f94e257aad608 8
compare_builds
fixture skip
exercise 75d27f250d609e6e7557fdb313a7d62f5ef09b67ed04b1b0fd427022cfdbe833 6
echo 'Checked 57 claims for discarded call results, including writes and failed preconditions.'
