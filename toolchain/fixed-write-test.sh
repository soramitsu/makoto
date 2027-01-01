#!/bin/sh
# A direct optional scalar may fill a fixed local array. Evaluate the
# index once and check its bound before the right operand's first effect.
set -eu
test "$#" -gt 0
ulimit -c 0
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-fixed-writes.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/source" <<'MKT'
fn unsigned(data: &[u8], i: usize) -> Option<u64> uses io {
    print_uint(i as u64);
    if i >= data.len() || data[i] == 0 { return None; }
    Some(data[i] as u64)
}
fn index(i: usize) -> usize uses io {
    print_str("i");
    i
}
fn before(data: &[u8], at: usize) -> Option<[u64;56]> uses io,alloc {
    let mut fields: Vec<usize> = vec_new();
    let room = vec_try_reserve(&mut fields,3);
    if !room { return None; }
    for k in 0usize..3usize { vec_push(&mut fields,k); }
    let mut x = [0u64;56];
    for j in 0usize..3usize {
        if j >= fields.len() { return None; }
        x[index(j+at)] = unsigned(&data,fields[j])?;
    }
    Some(x)
}
fn read(data: &[u8]) -> Option<u64> uses io,alloc {
    let mut expected = before(&data,0)?;
    expected[0] = expected[0]+4;
    if expected[55] != 0 { return None; }
    Some(expected[0]+expected[1]+expected[2])
}
fn main() -> u8 uses io,alloc {
    if read(b"") != None { return 1; }
    if read(b"A") != None { return 2; }
    if read(b"ABC") != Some(202) { return 3; }
    0
}
MKT
cat > "$tmp/widths" <<'MKT'
fn first(s: &[u8]) -> Option<u8> {
    if s.len() == 0 { return None; }
    Some(s[0])
}
fn size(s: &[u8]) -> Option<usize> {
    if s.len() < 2 { return None; }
    Some(s.len())
}
fn flag(value: bool) -> Option<bool> {
    if !value { return None; }
    Some(true)
}
fn code(value: bool) -> Option<u32> {
    if !value { return None; }
    Some(4)
}
fn signed(value: bool) -> Option<i64> {
    if !value { return None; }
    Some(-41)
}
fn more(s: &[u8]) -> Option<bool> {
    let mut bytes = [0u8;2];
    let mut sizes = [0usize;2];
    let mut words = [0u32;2];
    let mut okay = [false;2];
    let mut marks = [0i64;2];
    bytes[1] = first(&s)?;
    sizes[1] = size(&s)?;
    words[1] = code(bytes[1] == 65)?;
    okay[1] = flag(sizes[1] == 2)?;
    marks[1] = signed(okay[1])?;
    Some(bytes[1] == 65 && words[1] == 4 && okay[1] && marks[1] == -41)
}
fn main() -> u8 {
    if more(b"") != None || more(b"A") != None || more(b"BB") != None { return 1; }
    if more(b"ABC") != None || more(b"AB") != Some(true) { return 2; }
    0
}
MKT
cat > "$tmp/safe" <<'MKT'
fn unsigned(data: &[u8], i: usize) -> Option<u64> uses io {
    print_uint(i as u64);
    if i >= data.len() || data[i] == 0 { return None; }
    Some(data[i] as u64)
}
fn before(data: &[u8]) -> Option<[u64;56]> uses io,alloc {
    let mut fields: Vec<usize> = vec_new();
    let room = vec_try_reserve(&mut fields,1);
    if !room { return None; }
    vec_push(&mut fields,0);
    let one = vec_try_reserve(&mut fields,1);
    if !one { return None; }
    vec_push(&mut fields,1);
    let two = vec_try_reserve(&mut fields,1);
    if !two { return None; }
    vec_push(&mut fields,2);
    let mut x = [0u64;56];
    for j in 0usize..3usize {
        if j >= fields.len() || j >= 56 { return None; }
        x[j] = unsigned(&data,fields[j])?;
    }
    Some(x)
}
fn read(data: &[u8]) -> Option<u64> uses io,alloc {
    let mut expected = before(&data)?;
    if expected[0] != 65 || expected[1] != 66 { return None; }
    expected[0] = 4;
    if expected[55] != 0 { return None; }
    if expected[0] != 4 { return None; }
    Some(expected[2])
}
fn main() -> u8 uses io,alloc {
    if read(b"") != None { return 1; }
    if read(b"A") != None { return 2; }
    if read(b"ABC") != Some(67) { return 3; }
    0
}
MKT
if [ -n "${S0:-}" ]; then
    for client in widths safe bad-index; do
        package=$tmp/$client-reference
        mkdir -p "$package/src"
        cat > "$package/Kamotsu.toml" <<'MANIFEST'
[package]
name = "case_check"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"
[capabilities]
io = true
alloc = true
MANIFEST
        if [ "$client" = bad-index ]; then
            sed 's/x\[j\] = unsigned/x[56] = unsigned/' "$tmp/safe" > "$package/src/main.mkt"
            if "$S0" --package "$package" build > "$package/build.log" 2>&1; then exit 1; fi
            grep -q 'bounds' "$package/build.log"
            test ! -x "$package/target/debug/case_check"
        else
            cp "$tmp/$client" "$package/src/main.mkt"
            "$S0" --package "$package" build > "$package/build.log" 2>&1 || { cat "$package/build.log"; exit 1; }
            grep 'proof replay accepted all' "$package/build.log"
            "$package/target/debug/case_check" > "$tmp/$client.ref"
        fi
    done
fi
build() {
    "$tool" < "$1" > "$tmp/client.c"
    set -- -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all; fi
    "${CC:-cc}" "$@" "$tmp/client.c" -o "$tmp/run"
}
reject() {
    sed "$1" "$tmp/source" > "$tmp/bad"
    if cmp -s "$tmp/source" "$tmp/bad"; then echo "Missing control for $1" >&2; exit 1; fi
    rc=0
    "$tool" < "$tmp/bad" > "$tmp/invalid.c" 2> "$tmp/reason" || rc=$?
    test "$rc" = 1 && grep -q 'unsupported or invalid' "$tmp/reason" || {
        echo "Expected refusal for $1" >&2; exit 1;
    }
}
for tool do
    build "$tmp/source"
    "$tmp/run" > "$tmp/trace"
    test "$(cat "$tmp/trace")" = i0i0i1i0i1i2
    awk '
        / = f_[0-9]+_index\(/ {
            index_name=$2
            if (getline <= 0 || $0 != "check(" index_name "<v_x.len);") exit 1
            checks++
        }
        / = f_[0-9]+_unsigned\(/ {
            result=$2
            if (getline <= 0 || $0 != "if(!" result ".some){") exit 1
            if (getline <= 0 || $0 != "free(v_fields.data);") exit 1
            if (getline <= 0 || $0 !~ /^return \(m_record_[0-9]+ \)\{0\};\}$/) exit 1
            if (getline <= 0 || $0 != "v_x.data[" index_name "] = " result ".value;") exit 1
            paths++
        }
        END { if (paths != 1 || checks != 1) exit 1 }
    ' "$tmp/client.c" || { echo 'Expected checked index, failure cleanup and guarded write' >&2; exit 1; }
    build "$tmp/widths"
    "$tmp/run" > "$tmp/widths.out"
    build "$tmp/safe"
    "$tmp/run" > "$tmp/safe.out"
    test "$(cat "$tmp/safe.out")" = 001012
    if [ -n "${S0:-}" ]; then
        cmp "$tmp/widths.ref" "$tmp/widths.out"
        cmp "$tmp/safe.ref" "$tmp/safe.out"
        echo "Reference outputs matched and the invalid fixed index failed proof."
    fi
    reject 's/let mut x =/let x =/'
    reject '/x\[index/s/ = unsigned/ += unsigned/'
    reject '/x\[index/s/ = unsigned/ ^= unsigned/'
    reject '/x\[index/s/fields\[j\])?/fields[j])??/'
    reject '/x\[index/s/fields\[j\])?/fields[j])/'
    reject '/x\[index/s/fields\[j\])?/fields[j])? + 1/'
    reject '/x\[index/s/unsigned/missing/'
    reject '/x\[index/s/\&data/\&mut data/'
    reject '/x\[index/s/fields\[j\]/false/'
    reject '/x\[index/s/index(j+at)/true/'
    reject '/^fn unsigned/s/Option<u64>/Option<usize>/;s/data\[i\] as u64/data[i] as usize/'
    reject '/^fn before/s/ uses io,alloc/ uses alloc/'
    sed 's/let mut expected = before(\&data,0)?;/let mut expected = before(\&data,56)?;/' "$tmp/source" > "$tmp/bad"
    build "$tmp/bad"
    rc=0
    "$tmp/run" > "$tmp/trace" 2> "$tmp/error" || rc=$?
    test "$rc" = 101 && grep -q 'Makoto runtime check failed' "$tmp/error" && test "$(cat "$tmp/trace")" = i || {
        echo 'Expected a bounds trap before the right operand' >&2; exit 1;
    }
done
echo 'Fixed indexed propagation passed six scalar types, failure cleanup, 12 refusals and pre-call bounds trap.'
