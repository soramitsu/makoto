#!/bin/sh
# Pins bind independent ordinary-source exports, including the exact selector and join equations.
set -eu
export LC_ALL=C
derive=$1
driver=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-loop-edges.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
root=$work/view
body=$root/src/view.mkt
spec=$root/src/view.spec.mkt
wire=$work/proof
model=source-model-v57
issue=issue-model-selections-v57
check=source-model-selections-v57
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
    printf 'makoto-source-model/57 archive-coverage-v276 %s sha256:%s sha256:%s %s\n' \
        "$(cut -d' ' -f2 "$work/lock")" "$1" "$1" "$2" > "$work/pin"
}

exercise() {
    count=$2
    pin "$1" "$count"
    "$derive" source-model-candidate-v57 "$root" "$work/lock" > "$work/candidate"
    cmp "$work/pin" "$work/candidate"
    "$derive" "$model" "$root" "$work/pin" > "$work/report"
    grep -Fxq "$count source model obligations verified, including 0 checked weakenings." "$work/report"
    "$derive" "$issue" "$root" "$work/pin" > "$wire"
    test "$(wc -l < "$wire")" -eq "$count"
    test "$(grep -c '"profile":"makoto-model-selection/57","method":[1-9][0-9]*}$' "$wire")" -eq "$count"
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

fixture() {
    cat > "$spec" <<MKT
pub fn advance(limit: usize) -> usize
    ensures $1;
MKT
    cat > "$body" <<MKT
pub fn advance(limit: usize) -> usize {
    let mut cursor: usize = 0;
    while cursor < limit
        invariant cursor <= limit
        decreases limit - cursor
    {
        if cursor == 2 { break; }
        $3
        cursor += 1;
    }
    $2
}
MKT
}

bound='result <= limit'
two='if cursor == 5 { break; }'
three="$two
        if cursor == 9 { cursor = limit; break; }"
fixture "$bound" cursor "$two"
exercise bc58b84615e0275f70cce105635fdf7d626f3d316f80be83860c3857de1b0bdf 5
compare_builds
refuse 1 source-model-candidate-v56 "$root" "$work/lock"
refuse 1 source-model-selections-v56 "$root" "$work/pin" "$wire"
sed '1s@"profile":"makoto-model-selection/57"@"profile":"makoto-model-selection/56"@' "$wire" > "$work/bad"
if cmp -s "$wire" "$work/bad"; then exit 1; fi
refuse 1 "$check" "$root" "$work/pin" "$work/bad" --build
sed '$d' "$wire" > "$work/bad"
refuse 1 "$check" "$root" "$work/pin" "$work/bad" --build-checked
sed '1p' "$wire" > "$work/bad"
refuse 1 "$check" "$root" "$work/pin" "$work/bad" --build

# limit=3 reaches the first break with cursor=2. The postcondition
# remains false with both the original and recomputed source locks.
fixture 'result == limit' cursor "$two"
refuse 1 "$check" "$root" "$work/pin" "$wire" --build
pin 20286593b7788b2ec8b20c350be733ca1b5452745cf5d36d0393ce87bce5abec 5
refuse 3 "$model" "$root" "$work/pin" --build-checked
grep -Fxq 'open view::advance#s12.postcondition.1' "$work/err"

fixture "$bound" cursor ''
exercise 45217060c77a678430c7db84ba674f2707da7e217d4e96ebec9d161f8b60adc8 5
fixture "$bound" cursor 'if cursor == 5 { cursor += 1; break; }'
exercise 578369026c4d3c16adfc9d756622c790328fbd7b2665f47de3defcacafa9a7c8 6
compare_builds
fixture "$bound" cursor "$three"
exercise 5246fd6d1d4addd12d6c3123921726607756d9e24f8976a37ab502709d717122 5
fixture "$bound" cursor "$three
        if cursor == 12 { break; }
        if cursor == 15 { break; }
        if cursor == 20 { break; }"
exercise 6a6adae8dc83380d058b1d35c02b2840d0d86dfa3a1c6536f61738d7b864d0f6 5

# Independent selectors for nested loops share a prefix of names.
fixture "$bound" cursor 'let mut j: usize = 0;
        while j < cursor
            invariant j <= cursor
            decreases cursor - j
        {
            if j == 1 { break; }
            if j == 4 { break; }
            j += 1;
        }
        if j == 0 { break; }'
exercise 0330138621fe7927747373ae28ea071fb3947f0b80f6a10d1710f4baeffc0b01 9
compare_builds

fixture 'result == 1' 1 "$two"
exercise d5f8dbfad4c3e26136c1af22a74309bb21f760506057f67008d4d0e9c3d79539 5
fixture 'result == 2' 1 "$two"
refuse 1 "$check" "$root" "$work/pin" "$wire" --build-checked
pin 56226edcdeed2eb59cc42e0dd9a98613a6f43f0c40bb2ea8a810518d5210e55a 5
refuse 3 "$model" "$root" "$work/pin" --build
grep -Fxq 'open view::advance#s12.postcondition.1' "$work/err"

# The collector supports 64 breaks. Check the independently pinned
# statement export at that boundary, without authorizing a build.
i=1
extra=''
while test "$i" -lt 64;do
    extra="$extra
        if cursor == $((20+i)) { break; }"
    i=$((i+1))
done
fixture "$bound" cursor "$extra"
pin 8ca898eaa4efce36bced2348998b2d4d007ae4fdd4dfba30dba714981bbd1141 5
"$derive" export-model-v1 "$root" "$work/pin" --ordinary > "$work/boundary"
test "$(wc -c < "$work/boundary")" -eq 313392

# A further edge must fail before any proof or code can be issued.
fixture "$bound" cursor "$extra
        if cursor == 84 { break; }"
pin 2c1d5d7966778f729a0e0b8601e1366751846b09295cc65e714dbd9fa1af96f6 5
refuse 1 export-model-v1 "$root" "$work/pin" --ordinary
refuse 1 source-model-candidate-v57 "$root" "$work/lock"
echo 'Verified 40 obligations in seven loop fixtures and refused false results, excess edges and changed evidence.'
