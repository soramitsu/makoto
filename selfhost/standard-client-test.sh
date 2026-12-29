#!/bin/sh
# Exercise public imports through both locked package builds and compare
# the checked program with a direct compilation of the locked stream.
set -eu
driver=${1:?package manager}
checked=${2:?checked compiler}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-standard-client.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$tmp/src"
cat > "$tmp/Kamotsu.toml" <<'EOF'
[package]
name = "standard_client"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[capabilities]
alloc = true
EOF
run() {
    "$driver" lock "$tmp" > "$tmp/pin"
    "$driver" locked "$tmp" "$tmp/pin" > "$tmp/input"
    [ "$(grep -c '^#file ' "$tmp/input")" -eq "$1" ]
    "$driver" build-locked "$tmp" "$tmp/pin" > "$tmp/normal.c"
    "$driver" build-checked-locked "$tmp" "$tmp/pin" > "$tmp/checked.c"
    "$checked" < "$tmp/input" > "$tmp/direct.c"
    cmp "$tmp/checked.c" "$tmp/direct.c"
    [ "$(grep -c '^m_bool admitted=1;' "$tmp/checked.c")" -eq "$2" ]
    for mode in normal checked; do
        for test in 0 1; do
            set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types
            if [ "${SANITIZE:-0}" = 1 ]; then
                set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
            fi
            if [ "$test" = 1 ]; then set -- "$@" -DMAKOTO_TEST; fi
            "${CC:-cc}" "$@" "$tmp/$mode.c" -o "$tmp/program"
            "$tmp/program"
        done
    done
}
cat > "$tmp/src/main.mkt" <<'EOF'
use std::cmp::Ord;
use std::cmp::Clone;
use std::cmp::Ordering;
fn main() {
    let a = 9u64;
    let b = 17u64;
    let saved = u64::clone(&a);
    let lower = u64::cmp(&a, &b);
    let same = u64::cmp(&saved, &a);
    let higher = u64::cmp(&b, &a);
    assert lower == Ordering::Less;
    assert same == Ordering::Equal;
    assert higher == Ordering::Greater;
}
EOF
run 1 4
cat > "$tmp/src/main.mkt" <<'EOF'
use std::byte_writer::writer;
use std::byte_writer::put;
use std::byte_writer::number;
use std::byte_writer::hexadecimal;
use std::byte_writer::finish;
use std::bytes::equal;
fn main() uses alloc {
    let mut out = writer();
    put(&mut out, b"key");
    number(&mut out, 75);
    hexadecimal(&mut out, 15, 3);
    let ready = finish(out);
    match ready {
        Some(bytes) => { assert equal(&bytes, b"key7500f"); },
        None => { assert false; },
    }
}
EOF
run 3 30
cat > "$tmp/src/main.mkt" <<'EOF'
use std::byte_fields::Span;
use std::byte_fields::line;
use std::byte_fields::word;
use std::source_text::unique;
use std::little_endian::store32;
use std::little_endian::load32;
fn main() {
    match line(b"x\r\nb", 0) {
        Some(s) => { assert s.start == 0 && s.end == 1 && s.next == 3; },
        None => { assert false; },
    }
    match word(b"  read  ", 0) {
        Some(w) => { assert w.start == 2 && w.end == 6; },
        None => { assert false; },
    }
    let once = unique(b"alpha beta", b"beta");
    assert once;
    let mut output: [u8; 6] = [204u8; 6];
    let ok = store32(&mut output, 1, 16909060);
    assert ok && output[0] == 204 && output[1] == 4 && output[4] == 1 && output[5] == 204;
    let full = load32(&output, 1);
    assert full == 16909060;
    let short = store32(&mut output, 3, 0);
    assert !short;
    assert output[3] == 2;
}
EOF
# byte_fields contributes seven separated and eight identifier
# proposals in addition to the earlier 67 in this import closure.
run 4 82
echo 'Locked comparison, writer, field, source text and endian clients passed with 116 checked examples.'
