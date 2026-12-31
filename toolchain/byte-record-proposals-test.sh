#!/bin/sh
# A closed record supplies the proposed bytes and success flag. A
# contract checks each proposal, including negative and absent cases.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-buffer-examples.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
ulimit -c 0
test "$#" -gt 0
cat > "$tmp/input" <<'MKT'
mod buffers;
fn main() {}
#file buffers
pub fn create() -> Buffer {
    Buffer { data: vec_new(), ok: true }
}
pub fn finish(out: Buffer) -> Option<Vec<u8>> {
    if !out.ok { return None; }
    let mut active = out;
    let data = mem_replace(&mut active.data,vec_new());
    Some(data)
}
#spec buffers
pub struct Buffer {
    data: Vec<u8>,
    ok: bool,
}
pub fn create() -> Buffer uses alloc
    ensures result.ok && result.data.len() == 0;
pub fn finish(out: Buffer) -> Option<Vec<u8>> uses alloc
    ensures match result {
        Some(bytes) => out.ok && bytes.len() == out.data.len() && bytes@ == out.data@,
        None => !out.ok,
    };
example create() admits Buffer { data: [], ok: true };
example create() forbids Buffer { data: [], ok: false };
example create() forbids Buffer { data: [1], ok: true };
example finish(Buffer { data: [65], ok: true }) admits Some([65]);
example finish(Buffer { data: [65], ok: false }) forbids Some([65]);
example finish(Buffer { data: [65], ok: false }) admits None;
example finish(Buffer { data: [65], ok: true }) forbids Some([64]);
example finish(Buffer { data: [], ok: true }) forbids None;
MKT
build() {
    "$tool" < "$1" > "$tmp/code.c"
    set -- -std=c11 -DMAKOTO_TEST -Werror=return-type -Werror=incompatible-pointer-types
    if test "${SANITIZE:-0}" = 1; then set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all; fi
    "${CC:-cc}" "$@" "$tmp/code.c" -o "$tmp/run"
}
for tool do :; done
build "$tmp/input"
"$tmp/run"
test "$(grep -c 'm_bool admitted=' "$tmp/code.c")" = 8
for change in 's/create() admits/create() forbids/' 's/forbids Some(\[64\])/admits Some([64])/' 's/admits None/forbids None/'; do
    sed "$change" "$tmp/input" > "$tmp/bad"
    build "$tmp/bad"
    code=0
    "$tmp/run" > "$tmp/out" 2>&1 || code=$?
    test "$code" = 101 && grep -q 'Makoto runtime check failed' "$tmp/out" || {
        echo "Expected a failed example for $change" >&2; exit 1;
    }
done
for change in 's/ok: false/ok: 0/' 's/\[65\], ok/[256], ok/' 's/Some(\[64\])/Some([256])/' 's/data: \[1\]/missing: [1]/';do
    sed "$change" "$tmp/input" > "$tmp/bad"
    code=0
    "$tool" < "$tmp/bad" > "$tmp/invalid.c" 2> "$tmp/err" || code=$?
    test "$code" = 1 && grep -q 'unsupported or invalid' "$tmp/err" || {
        echo "Invalid example accepted for $change" >&2; exit 1;
    }
done
echo 'Byte record proposals passed eight checks, four refusals and three failed examples.'
