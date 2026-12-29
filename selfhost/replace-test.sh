#!/bin/sh
# The caller keeps its old byte vector live during the call. On success
# it drops the previous allocation. On failure the usual scope cleanup runs.
set -eu
test "$#" -gt 0
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-fallible-assignment.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/input" <<'MKT'
mod rows;
fn run(fail: bool) -> Option<usize> uses alloc {
    let mut dst: Vec<u8> = vec_new();
    if !vec_try_reserve(&mut dst, 1) { return None; }
    vec_push(&mut dst, 1);
    for i in 0usize..4usize {
        let abort = fail && i == 2;
        dst = rows::copy(&dst, abort)?;
    }
    if dst.len() != 1 { return Some(0); }
    Some(dst[0] as usize)
}
fn main() -> u8 uses alloc {
    if run(false) != Some(5) { return 1; }
    if run(true) != None { return 2; }
    0
}
#file rows
pub fn copy(input: &[u8], abort: bool) -> Option<Vec<u8>> uses alloc {
    let mut fresh: Vec<u8> = vec_new();
    if !vec_try_reserve(&mut fresh, 1) { return None; }
    if abort || input.len() != 1 { return None; }
    vec_push(&mut fresh, input[0] + 1);
    Some(fresh)
}
MKT
reject() {
    sed "$1" "$work/input" > "$work/bad"
    if cmp -s "$work/input" "$work/bad"; then echo "Missing edit $1" >&2; exit 1; fi
    rc=0
    "$tool" < "$work/bad" > "$work/bad.c" 2> "$work/log" || rc=$?
    if [ "$rc" != 1 ] || ! grep -q 'unsupported or invalid' "$work/log"; then
        echo "Unexpected compiler result for $1 ($rc)" >&2; exit 1
    fi
}
build() {
    "$tool" < "$1" > "$work/out.c"
    set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all; fi
    "${CC:-cc}" "$@" "$work/out.c" -o "$work/run"
    "$work/run"
}
for tool do
    build "$work/input"
    reject 's/dst = rows::copy(\&dst, abort)?;/dst = Some(dst)?;/'
    reject 's/dst = rows::copy(\&dst, abort)?;/let pending = rows::copy(\&dst, abort); dst = pending?;/'
    reject 's/abort)?;/abort);/'
    reject 's/abort)?;/abort)??;/'
    reject 's/abort)?;/abort)? + 1;/'
    reject 's/rows::copy(\&dst/rows::copy(\&mut dst/'
    reject 's/dst = rows::copy(\&dst, abort)?;/dst = run(false)?;/'
    reject 's/let mut dst/let dst/'
done
echo 'Fallible vector replacement, propagation and eight refusal controls passed.'
