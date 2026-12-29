#!/bin/sh
# Independent S0 exports cover every definition, ordered ID and claim.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
derive=$1
driver=$2
export LC_ALL=C
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-state-v34.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pkg=$work/cursor
mkdir -p "$pkg/src"
body=$pkg/src/buffer.mkt
pin=$work/pin
cat > "$pkg/Kamotsu.toml" <<'SOURCE'
[package]
name = "cursor"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[library]
modules = ["digit", "buffer"]

[verification]
memory_safety = "required"
arithmetic_safety = "required"
functional_correctness = "required"
concurrency_safety = "required"
verified_dependencies = true
verified_codegen = false
allow_unproven_assumptions = false
SOURCE
cat > "$pkg/src/digit.spec.mkt" <<'SOURCE'
pub enum Mode {
    Decimal,
    Upper,
}
pub fn byte(value: u8, mode: Mode) -> u8
    ensures result <= 255;
example byte(1, Mode::Decimal) == 49;
example byte(1, Mode::Upper) != 49;
SOURCE
cat > "$pkg/src/digit.mkt" <<'SOURCE'
pub fn byte(value: u8, mode: Mode) -> u8 {
    if value > 9 { return 0; }
    if mode == Mode::Decimal { value + 48 } else { value + 65 }
}
SOURCE
cat > "$pkg/src/buffer.spec.mkt" <<'SOURCE'
#[contract_model("sha256:3eb56e43fc8c301128baaa7c5a50b37520fac7552ed78f030a6b161fbb5e6c8d")]
pub fn write(n: u64, out: &mut [u8]) -> Option<usize>
    ensures result == (if out.len() < 2 { None } else { Some(2usize) });
example write(9, [7] => [7]) == None;
example write(12, [0u8; 2] => b"12") != None;
SOURCE
cat > "$pkg/src/buffer.mkt" <<'SOURCE'
use digit::Mode;

struct Cursor {
    pos: usize,
    failed: bool,
}

fn append(cursor: &mut Cursor, out: &mut [u8], value: u8) {
    if cursor.pos >= out.len() {
        cursor.failed = true;
        return;
    }
    out[cursor.pos] = value;
    cursor.pos += 1;
}

pub fn write(n: u64, out: &mut [u8]) -> Option<usize> {
    if out.len() < 2 { return None; }
    let mut cursor = Cursor { pos: 0, failed: false };
    let mut digits = n;
    digits /= 10;
    let tens = digit::byte((digits % 10) as u8, Mode::Decimal);
    let units = digit::byte((n % 10) as u8, Mode::Decimal);
    append(&mut cursor, &mut out, tens);
    append(&mut cursor, &mut out, units);
    if cursor.failed { None } else { Some(cursor.pos) }
}

#[test]
fn check_bytes() {
    let mut out = [0u8; 2];
    let count = write(18446744073709551615u64, &mut out);
    let expected = b"15";
    assert count == Some(2usize) && out == expected;
}
SOURCE
reject() {
    rc=0
    "$derive" "$@" > "$work/rejected" 2> "$work/errors" || rc=$?
    test "$rc" = 1 && test ! -s "$work/rejected"
}
archives() {
    "$driver" lock "$pkg" > "$work/lock"
    grep -Fxq "makoto-seed/1 sha256:$1" "$work/lock"
    printf 'makoto-source-model/34 archive-coverage-v230 sha256:%s sha256:%s sha256:%s 22\n' "$1" "$2" "$3" > "$pin"
    "$derive" export-model-v1 "$pkg" "$pin" --ordinary > "$work/ordinary"
    "$derive" export-model-v1 "$pkg" "$pin" --published > "$work/published"
    test "$(shasum -a 256 < "$work/ordinary" | cut -d' ' -f1)" = "$2"
    test "$(shasum -a 256 < "$work/published" | cut -d' ' -f1)" = "$3"
    printf 'makoto-source-model/34 archive-coverage-v230 sha256:%s sha256:%s sha256:%s 22\n' "$1" "$3" "$2" > "$work/swapped"
    reject export-model-v1 "$pkg" "$work/swapped" --published
}
archives f1f4805308709a45e31dc04cec585aa7e99689e43dec0c354e51b5da28db351c \
    db7d534c8c3508662d1efe0a351f46e4d97a2ddc06624cd54f0bd3df07b50493 \
    014d5f20139fab6dadf79fc90b493d96b04b96fb68d54df1dc1cc41ad17f780d
sed 's@model/34 archive-coverage-v230@model/31 archive-coverage-v224@' "$pin" > "$work/old"
reject export-model-v1 "$pkg" "$work/old" --published
sed 's/let expected = b"15";/let expected = b"16";/' "$body" > "$work/wrong"
cp "$work/wrong" "$body"
reject export-model-v1 "$pkg" "$pin" --ordinary
archives 3e42eb788df2fad3ead737b30fb9326cb94a2bacfe468f008f231d208eec019d \
    ce9b8f44e9d90e4d89c5928a2834ae039dddda4b8440c6d391476110d3f81cab \
    c151ea915c0981a1e852f2ae05015fe75979bc4ef86faf33cfb1ea0e2ef86aba
rc=0
"$derive" source-model-v34 "$pkg" "$pin" > "$work/coverage" || rc=$?
test "$rc" = 3
grep -Fxq 'open buffer::check_bytes#s4.assert.1' "$work/coverage"
grep -q '^total 22 .* open [1-9]' "$work/coverage"
rc=0
"$derive" source-model-candidate-v34 "$pkg" "$work/lock" > "$work/receipt" 2> "$work/diagnostic" || rc=$?
test "$rc" = 3
test ! -s "$work/receipt"
grep -Fxq 'open buffer::check_bytes#s4.assert.1' "$work/diagnostic"
