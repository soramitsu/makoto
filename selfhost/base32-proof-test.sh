#!/bin/sh
# Check the original examples separately from the encoder and decoder
# tests. A reached proof assertion or lemma exit must affect execution.
set -eu
package=$1
checked=$2
catalog=$3
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-base32-proof.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Base32 contract regression failed (%s)\n' "$1" >&2; exit 1; }
"$package" source "$catalog/data_encoding" > "$tmp/library"
[ "$(grep -c '^lemma ' "$tmp/library")" -eq 15 ] || fail 'lemma inventory'
[ "$(grep -c '^example ' "$tmp/library")" -eq 25 ] || fail 'example inventory'
"$checked" < "$tmp/library" > "$tmp/test.c"
[ "$(grep -c '^static void model_.*{' "$tmp/test.c")" -eq 15 ] || fail 'generated lemmas'
[ "$(grep -c '^m_bool admitted=1;' "$tmp/test.c")" -eq 25 ] || fail 'generated examples'
cc -std=c11 -Werror=return-type -O1 -DMAKOTO_TEST "$tmp/test.c" -o "$tmp/examples"
"$tmp/examples" || fail 'original examples'
sed '/^fn main() {}$/,$d' "$tmp/library" > "$tmp/source"
cat >> "$tmp/source" <<'MKT'
fn main() {
    let mut out=[0u8;5];
    let first=base32::decode_nopad(b"MY",&mut out[0..1]);
    assert first == Ok(1);
    let next=base32::decode_pad(b"MY======",&mut out);
    assert next == Ok(1);
}
MKT
sed '1,/^fn main() {}$/d' "$tmp/library" >> "$tmp/source"
run() {
    "$checked" < "$1" > "$tmp/test.c" || fail "$1"
    cc -std=c11 -O1 -Werror=return-type "$tmp/test.c" -o "$tmp/test"
    result=0
    "$tmp/test" > "$tmp/out" 2> "$tmp/err" || result=$?
    [ "$result" -eq "$2" ] || fail "$1 returned $result"
}
run "$tmp/source" 0
mutate() {
    sed "$1" "$tmp/source" > "$tmp/changed"
    if cmp -s "$tmp/source" "$tmp/changed"; then fail "$1 absent"; fi
}
while read -r rule; do
    mutate "$rule"
    run "$tmp/changed" 101
done <<'TRAPS'
/^lemma valid_intro/,/^}/s/requires nopad_len_ok/requires !nopad_len_ok/
/^lemma valid_intro/,/^}/s/ensures nopad_valid/ensures !nopad_valid/
/^lemma blocks_ok_step/,/^}/s/ensures blocks_ok/ensures !blocks_ok/
s/ensures output@.len() == old(output)@.len()/ensures output@.len() != old(output)@.len()/
TRAPS
while read -r rule; do
    mutate "$rule"
    result=0
    "$checked" < "$tmp/changed" > "$tmp/test.c" 2> "$tmp/err" || result=$?
    [ "$result" -eq 1 ] || fail "$rule"
done <<'BAD'
s/ensures output@.len() == old(output)@.len()/ensures output@.len(1) == old(output)@.len()/
s/ensures output@.len() == old(output)@.len()/ensures output@.len() == old(output)@.bogus()/
/^lemma valid_intro/,/^}/s/ensures nopad_valid(s)/ensures no_such_model(s)/
s/valid_intro(input@);/valid_intro(true);/
BAD
echo 'Base32 passed 25 closed examples with 15 emitted lemmas, four runtime traps and four malformed sources refused.'
