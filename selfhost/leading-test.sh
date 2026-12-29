#!/bin/sh
# Evaluate a fallible scalar before creating a shared byte view.
set -eu
test "$#" -gt 0
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-leading.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/source" <<'MKT'
mod project;
fn mutate(data: &mut Vec<u8>) -> Option<usize> { Some(data.len()) }
fn procedure(i: usize) -> Option<usize> uses io {
    print_str("p");
    if i == 0 { return None; }
    Some(i)
}
fn selected(i: usize) -> Option<u8> uses io,alloc {
    let mut kept: Vec<u8> = vec_new();
    if !vec_try_reserve(&mut kept,1) { return None; }
    vec_push(&mut kept,65);
    let key = project::project(procedure(i)?,&kept)?;
    Some(key[0]+kept[0])
}
fn main() -> u8 uses io,alloc {
    if selected(0) != None { return 1; }
    if selected(2) != None { return 2; }
    if selected(1) != Some(107) { return 3; }
    0
}
#file project
pub fn project(i: usize, bytes: &[u8]) -> Option<Vec<u8>> {
    print_str("s");
    if i != 1 || bytes.len() != 1 || bytes[0] != 65 { return None; }
    let mut text: Vec<u8> = vec_new();
    if !vec_try_reserve(&mut text,1) { return None; }
    vec_push(&mut text,42);
    Some(text)
}
#spec project
pub fn project(i: usize, bytes: &[u8]) -> Option<Vec<u8>> uses alloc,io
    ensures match result { Some(data) => data.len() == 1, None => true, };
MKT
reject() {
    sed "$1" "$tmp/source" > "$tmp/bad"
    if cmp -s "$tmp/bad" "$tmp/source"; then echo "Missing control for $1" >&2; exit 1; fi
    rc=0
    "$tool" < "$tmp/bad" > "$tmp/reject.c" 2> "$tmp/error" || rc=$?
    test "$rc" = 1 && grep -q 'unsupported or invalid' "$tmp/error" || {
        echo "Expected refusal for $1" >&2; exit 1;
    }
}
for tool do
    "$tool" < "$tmp/source" > "$tmp/client.c"
    set -- -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all; fi
    "${CC:-cc}" "$@" "$tmp/client.c" -o "$tmp/run"
    "$tmp/run" > "$tmp/out"
    test "$(cat "$tmp/out")" = ppsps
    awk '
        / = f_[0-9]+_(procedure|project)\(/ {
            if (getline <= 0 || $0 !~ /^if\(!t[0-9_]+\.some\)\{$/) exit 1
            if (getline <= 0 || $0 != "free(v_kept.data);") exit 1
            if (getline <= 0 || $0 != "return (m_opt_u8 ){0};}") exit 1
            paths++
        }
        END { if (paths != 2) exit 1 }
    ' "$tmp/client.c" || { echo 'Missing cleanup before failed initializer return' >&2; exit 1; }
    sed 's/?,&kept)/?,b"A")/' "$tmp/source" > "$tmp/literal"
    "$tool" < "$tmp/literal" > "$tmp/literal.c"
    "${CC:-cc}" "$@" "$tmp/literal.c" -o "$tmp/run"
    "$tmp/run" > "$tmp/out"
    test "$(cat "$tmp/out")" = ppsps
    reject 's/procedure(i)?/procedure(i)??/'
    reject 's/procedure(i)?/procedure(i)/'
    reject 's/procedure(i)?/procedure(i)? + 1/'
    reject 's/procedure(i)?/procedure(i)?,i/'
    reject 's/procedure(i)?/procedure(false)?/'
    reject 's/?,&kept)?/?,\&kept)??/'
    reject 's/?,&kept)?/?,\&kept)/'
    reject 's/?,&kept)?/?,\&mut kept)?/'
    reject 's/?,&kept)?/?,kept)?/'
    reject 's/?,&kept)?/?,\&kept[0..1])?/'
    reject 's/?,&kept)?/?,\&kept,\&kept)?/'
    reject 's/?,&kept)?/?,\&missing)?/'
    reject 's/procedure(i)?/mutate(\&mut kept)?/'
    reject '/^fn selected/s/ uses io,alloc/ uses alloc/'
done
echo 'Leading propagation passed shared and literal views, both cleanup paths and 14 refusals.'

