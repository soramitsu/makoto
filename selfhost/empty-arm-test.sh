#!/bin/sh
# A fallback vec_new() acquires the selected arm's byte element type.
# The other arm performs a fallible call only when reached.
set -eu
test "$#" -gt 0
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-empty-arm.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/source" <<'MKT'
fn lit(bytes: &[u8], at: usize) -> Option<Vec<u8>> uses io,alloc {
    print_str("x");
    if at >= bytes.len() { return None; }
    let mut text: Vec<u8> = vec_new();
    if !vec_try_reserve(&mut text,1) { return None; }
    vec_push(&mut text,bytes[at]);
    Some(text)
}
fn selected(call: bool, at: usize) -> Option<usize> uses io,alloc {
    let doc = lit(b"A",0)?;
    let callee = if call { lit(&doc,at)? } else { vec_new() };
    let values = if call { lit(&callee,at)? } else { vec_new() };
    if call && (callee[0] != 65 || values[0] != 65) { return None; }
    Some(callee.len()+values.len()+doc.len())
}
fn main() -> u8 uses io,alloc {
    if selected(false,1) != Some(1) { return 1; }
    if selected(true,1) != None { return 2; }
    if selected(true,0) != Some(3) { return 3; }
    0
}
MKT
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
    "$tool" < "$tmp/source" > "$tmp/client.c"
    set -- -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all; fi
    "${CC:-cc}" "$@" "$tmp/client.c" -o "$tmp/run"
    "$tmp/run" > "$tmp/trace"
    test "$(cat "$tmp/trace")" = xxxxxx
    reject '/let callee/s/vec_new()/vec_new(1)/'
    reject '/let callee/s/vec_new()/vec_new()?/'
    reject '/let callee/s/vec_new()/vec_new/'
    reject '/let callee/s/vec_new()/unknown()/'
    reject '/let callee/s/vec_new()/doc/'
    reject '/let callee/s/vec_new()/vec_new().len()/'
    reject '/let callee/s/vec_new()/b""/'
    reject '/let callee/s/,at)?/,at)/'
    reject '/let values/s/vec_new()/callee/'
    reject '/^fn selected/s/uses io,alloc/uses io/'
done
echo 'Two lazy empty buffers passed three outcomes and ten refusals.'
