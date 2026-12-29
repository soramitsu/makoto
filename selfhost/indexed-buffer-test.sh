#!/bin/sh
# Read a scalar from the bytes in a shared record. The caller owns
# the bytes across successful reads and short-circuited bounds checks.
set -eu
test "$#" -gt 0
ulimit -c 0
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-indexed-buffer.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/source" <<'MKT'
struct Inputs {
    start: usize,
    live: Vec<u8>,
}
fn select(inputs: &[Inputs], i: usize, id: usize) -> Option<u8> {
    if i >= inputs.len() || inputs[i].start != 4 { return None; }
    if id >= inputs[i].live.len() { return None; }
    if inputs[i].live[id] == 0 { return None; }
    if inputs[0].live[0] != 0 { return None; }
    Some(inputs[i].live[id])
}
fn run() -> Option<u8> uses alloc {
    let mut inputs: Vec<Inputs> = vec_new();
    if !vec_try_reserve(&mut inputs,1) { return None; }
    let mut live: Vec<u8> = vec_new();
    if !vec_try_reserve(&mut live,2) { return None; }
    vec_push(&mut live,0);
    vec_push(&mut live,17);
    vec_push(&mut inputs,Inputs { start:4,live:live });
    if select(&inputs,1,0) != None { return None; }
    if select(&inputs,0,2) != None { return None; }
    if select(&inputs,0,0) != None { return None; }
    select(&inputs,0,1)
}
fn main() -> u8 uses alloc {
    if run() != Some(17) { return 1; }
    0
}
MKT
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
bounds() {
    sed "$1" "$tmp/source" > "$tmp/bad"
    build "$tmp/bad"
    rc=0
    "$tmp/run" > "$tmp/out" 2>&1 || rc=$?
    test "$rc" = 101 && grep -q 'Makoto runtime check failed' "$tmp/out" || {
        echo "Expected selected bounds trap for $1" >&2; exit 1;
    }
}
for tool do
    build "$tmp/source"
    "$tmp/run"
    grep -Eq ' = v_inputs.data\[t[0-9_]+\].field_live.len;' "$tmp/client.c"
    grep -Eq ' = get\(view\(v_inputs.data\[t[0-9_]+\].field_live\),t[0-9_]+\);' "$tmp/client.c"
    reject 's/inputs\[i\].live.len()/inputs[i].missing.len()/'
    reject 's/inputs\[i\].live.len()/inputs[i].start.len()/'
    reject 's/inputs\[i\].live.len()/inputs[i].live.len(1)/'
    reject 's/inputs\[i\].live.len()/inputs[i].live.len/'
    reject 's/inputs\[i\].live.len()/inputs[i].live.capacity()/'
    reject 's/inputs\[i\].live.len()/inputs[true].live.len()/'
    reject 's/inputs\[i\].live\[id\]/inputs[i].live[false]/'
    reject 's/inputs\[i\].live\[id\]/inputs[i].live[id+1]/'
    reject 's/inputs\[i\].live\[id\]/inputs[i].start[id]/'
    reject 's/inputs\[i\].live\[id\]/inputs[i].missing[id]/'
    reject 's/inputs\[i\].live\[id\]/inputs[i].live[0..id]/'
    reject 's/Some(inputs\[i\].live\[id\])/let x = inputs[i].live; Some(x[id])/'
    reject 's/Some(inputs\[i\].live\[id\])/let x = \&inputs[i].live; Some(x[id])/'
    reject 's/Some(inputs\[i\].live\[id\])/inputs[i].live[id] = 1; Some(1)/'
    bounds 's/i >= inputs.len() || inputs\[i\].start != 4/inputs[i].live.len() != 2/'
    bounds '/if id >= inputs\[i\].live.len()/d'
done
echo 'Shared record byte lengths and reads passed 14 refusals and both bounds traps.'
