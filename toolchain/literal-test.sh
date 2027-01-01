#!/bin/sh
# Check byte values, including the distinction between \0 and an octal
# escape and between Makoto's two hex digits and C's unlimited run.
set -eu
export LC_ALL=C
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-literals.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'String literal test failed (%s)\n' "$1" >&2; exit 1; }

# Keep the oracle independent of the host C compiler's literal syntax.
awk 'BEGIN {for(i=0;i<256;i++) printf "\\x%02X", i}' > "$tmp/escapes"
i=0
while [ "$i" -lt 256 ]; do
    printf '%b' "\\0$(printf '%03o' "$i")"
    i=$((i+1))
done > "$tmp/expected"
printf '\0007\001f\377A\303\251\350\252\240\360\237\246\200\000\042\134\011\015\012' >> "$tmp/expected"
{
    printf 'fn main() uses io {\n    print_bytes(b"'
    cat "$tmp/escapes"
    cat <<'MKT'
");
    print_bytes(b"\07\x01f\xfFAé誠🦀");
    print_str("\0\"\\\t\r\n");
}
MKT
} > "$tmp/all"
# Use real control bytes in the source. The compiler must protect the
# generated C token and preserve CRLF as two bytes in the runtime value.
printf 'fn main() uses io { print_bytes(b"a\nb\r\nc\t\0017"); print_str("d\ne\tf"); }\n' > "$tmp/lines"
printf 'a\nb\r\nc\t\0017d\ne\tf' > "$tmp/lines.expected"
printf 'fn main() uses io { print_bytes(b"a\rb"); }\n' > "$tmp/bare-cr"
printf 'fn main() uses io { print_str("a\000b"); }\n' > "$tmp/raw-zero"
printf 'fn main() uses io { print_bytes(b"a\nb); }\n' > "$tmp/unclosed"
cat > "$tmp/table" <<'MKT'
const DATA: [u8; 6] = b"\xFfF\0誠";
fn main() {
    assert DATA[0] == 255;
    assert DATA[1] == 70;
    assert DATA[2] == 0;
    assert DATA[3] == 232;
    assert DATA[4] == 170;
    assert DATA[5] == 160;
}
MKT
# Exactly 65,535 decoded bytes, with one escape beyond the raw limit.
{
    printf 'fn main() uses io { print_bytes(b"'
    awk 'BEGIN {for(i=0;i<65534;i++) printf "a"}'
    printf '%s\n' '\xff"); }'
} > "$tmp/limit"
sed 's/\\xff/\\xff0/' "$tmp/limit" > "$tmp/excess"
build() {
    "$compiler" < "$tmp/$1" > "$tmp/test.c" || fail "$1 translation"
    cc -std=c11 -Werror=return-type "$tmp/test.c" -o "$tmp/test"
    "$tmp/test" > "$tmp/output"
}
reject() {
    if "$compiler" < "$tmp/$1" > "$tmp/test.c" 2> "$tmp/refusal"; then fail "accepted $1"; fi
}
for compiler do
    build all
    cmp "$tmp/expected" "$tmp/output"
    build lines
    cmp "$tmp/lines.expected" "$tmp/output"
    reject bare-cr
    reject raw-zero
    reject unclosed
    build table
    build limit
    [ "$(wc -c < "$tmp/output")" -eq 65535 ] || fail 'decoded limit'
    reject excess
    sed 's/6]/7]/' "$tmp/table" > "$tmp/bad-size"
    reject bad-size
    for esc in '\x' '\x0' '\xq0' '\x0q' '\7' '\u0031'; do
        printf 'fn main() uses io { print_bytes(b"%s"); }\n' "$esc" > "$tmp/bad"
        reject bad
    done
    for seq in '\200' '\300\200' '\340\237\277' '\355\240\200' '\360\217\277\277' '\364\220\200\200' '\342\202'; do
        printf 'fn main() uses io { print_bytes(b"%b"); }\n' "$seq" > "$tmp/bad-utf8"
        reject bad-utf8
    done
done
echo 'All 256 byte values, escaped constants, UTF-8 and decoded length checks passed.'
