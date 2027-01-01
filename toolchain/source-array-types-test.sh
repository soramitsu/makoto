#!/bin/sh
# Compare empty and singleton arrays with independent bootstrap statements.
set -eu
export LC_ALL=C
derive=$1
driver=$2
fixtures=$(dirname "$0")/maintainer/array-types.pins
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-array-types.XXXXXXXX")
trap 'rm -r "$work"' EXIT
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
    "$derive" "$@" > "$work/out" 2> "$work/diagnostic" || rc=$?
    if test "$rc" != "$expected" || test -s "$work/out"; then
        echo "Unexpected status or output for $1 ($rc)" >&2
        cat "$work/diagnostic" >&2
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
variant() {
    dir=$work/$1
    mkdir -p "$dir/src"
    cp "$pkg"/Kamotsu.toml "$dir/"
    printf '%s\n' 'mod cases;' 'fn main() {}' > "$dir/src/main.mkt"
    printf '%s\n' "pub fn test(x: usize) -> usize { $2 }" > "$dir/src/cases.mkt"
    printf '%s\n' "pub fn test(x: usize) -> usize ensures result == $3;" "example test(0usize) == $3;" 'example test(0usize) != 2;' > "$dir/src/cases.spec.mkt"
}
match() {
    variant "$@"
    "$driver" lock "$dir" > "$dir/lock"
    "$driver" locked "$dir" "$dir/lock" > "$dir/input"
}
refuse() {
    variant "$1" "$2" 1
    reject 1 source-payload-candidate-v2 "$dir"
    refused=$((refused + 1))
}
refused=0
for type in u8 u32 usize u64;do
    for n in 0 1;do
        match "$type$n" "let data = [0$type;$n]; data.len()" "$n"
    done
done
match empty 'let data = b""; data.len()' 0
match byte 'let data = b"a"; data.len()' 1
match write 'let mut data = [0usize;1]; data[0] = 1; data[0]' 1
refuse bad_write 'let mut data = [0u32;1]; data[0] = true; data.len()'
refuse wrong_width 'let mut data = [0u32;1]; data[0] = 1u64; data.len()'
refuse wrong_index 'let mut data = [0usize;1]; data[false] = 1; data.len()'
refuse wrong_read 'let data = [0usize;1]; data[true]'
refuse wrong_member 'let data = [0u32;1]; data[0]'
refuse empty_wrong_write 'let mut data = [0u32;0]; data[0] = false; data.len()'
refuse integer_length 'let data = 1BigInt; data.len()'
refuse integer_read 'let data = 1BigInt; let z = data[0]; 1'
refuse oversize 'let data = [0u32;65536]; data.len()'
refuse unknown 'let data = [0u32;k]; data.len()'
refuse bad_array 'let data: [u8;1] = [1u32]; data.len()'
match typed_write 'let mut data: [usize;1] = [0;1]; data[0] = 1; data[0]' 1
match typed_usize 'let data: [usize;1] = [0usize;1]; data.len()' 1
match typed_u64 'let data: [u64;1] = [0u64;1]; data.len()' 1
refuse wrong_repeat 'let data: [u32;1] = [0u64;1]; data.len()'
refuse wrong_repeat_narrow 'let data: [u8;1] = [1u32;1]; data.len()'
refuse wrong_usize 'let data: [usize;1] = [1u64;1]; data.len()'
refuse wrong_u64 'let data: [u64;1] = [1usize;1]; data.len()'
test "$refused" = 15
verified=0
while read -r name seed input archive count;do
    dir=$work/$name
    printf 'makoto-seed/1 %s\n' "$seed" > "$dir/expected"
    cmp "$dir/lock" "$dir/expected"
    test "sha256:$(digest < "$dir/input")" = "$input"
    printf 'makoto-source-payload/2 %s %s %s %s\n' "$seed" "$input" "$archive" "$count" > "$dir/expected"
    "$derive" source-payload-candidate-v2 "$dir" > "$dir/pin"
    cmp "$dir/pin" "$dir/expected"
    "$derive" issue-payload-v2 "$dir" "$dir/pin" > "$dir/evidence"
    "$derive" source-payload-v2 "$dir" "$dir/pin" "$dir/evidence" > "$dir/verified"
    grep -Fx "$count declared source payload proofs independently replayed." "$dir/verified" > /dev/null
    sed '$d' "$dir/evidence" > "$dir/short"
    reject 1 source-payload-v2 "$dir" "$dir/pin" "$dir/short"
    verified=$((verified + 1))
done < "$fixtures"
test "$verified" = 14
reject 1 source-payload-v2 "$work/u320" "$work/u320/pin" "$work/u321/evidence"
reject 1 source-payload-v2 "$work/u320" "$work/u320/pin" "$work/u80/evidence"
for action in build build-checked; do
    "$derive" source-payload-v2 "$work/u320" "$work/u320/pin" "$work/u320/evidence" "--$action" > "$work/verified.c"
    "$driver" "$action-locked" "$work/u320" "$work/u320/lock" > "$work/direct.c"
    test -s "$work/verified.c"
    cmp "$work/direct.c" "$work/verified.c"
    reject 1 source-payload-v2 "$work/u320" "$work/u320/pin" "$work/u80/evidence" "--$action"
done
echo 'Replayed 14 array packages and rejected 15 unsupported reads, writes and initializers.'
