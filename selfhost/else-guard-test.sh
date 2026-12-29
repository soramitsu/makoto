#!/bin/sh
# A reached else-if guard may propagate failure. The previous sibling
# does not run and none of its bindings are live in this guard.
set -eu
test "$#" -gt 0
ulimit -c 0
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-else-guard.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/source" <<'MKT'
struct Row { option: u64 }
fn read(bytes: &[u8]) -> Option<u64> uses io {
    print_str("x");
    if bytes.len() == 0 || bytes[0] == 48 { return None; }
    Some(bytes[0] as u64)
}
fn choose(mode: usize, data: &[u8], row: &Row) -> Option<u8> uses io,alloc {
    let mut live: Vec<u8> = vec_new();
    let room = vec_try_reserve(&mut live,1);
    if !room { return None; }
    vec_push(&mut live,4);
    if mode == 0 {
        let mut prior: Vec<u8> = vec_new();
        let space = vec_try_reserve(&mut prior,1);
        if !space { return None; }
        vec_push(&mut prior,1);
        return Some(prior[0]);
    } else if mode == 1 { return Some(2); }
    else if data.len() != 1 || read(&data)? != row.option { return Some(3); }
    else if read(&data)? == read(&data)? { return Some(live[0]); }
    Some(5)
}
fn main() -> u8 uses io,alloc {
    let row = Row { option: 65 };
    if choose(0,b"",&row) != Some(1) { return 1; }
    if choose(1,b"",&row) != Some(2) { return 2; }
    if choose(2,b"",&row) != Some(3) { return 3; }
    if choose(2,b"0",&row) != None { return 4; }
    if choose(2,b"B",&row) != Some(3) { return 5; }
    if choose(2,b"A",&row) != Some(4) { return 6; }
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
for tool do
    build "$tmp/source"
    "$tmp/run" > "$tmp/trace"
    test "$(cat "$tmp/trace")" = xxxxx
    awk '
        / = f_[0-9]+_read\(/ {
            if (getline <= 0 || $0 !~ /^if\(!t[0-9_]+\.some\)\{$/) exit 1
            if (getline <= 0 || $0 != "free(v_live.data);") exit 1
            if (getline <= 0 || $0 != "return (m_opt_u8 ){0};}") exit 1
            checks++
        }
        END { if (checks != 3) exit 1 }
    ' "$tmp/client.c" || { echo 'Expected three cleanups containing only the live owner' >&2; exit 1; }
    reject '/else if data/s/read(\&data)?/read(\&data)??/'
    reject '/else if data/s/read(\&data)?/read(\&data)/'
    reject '/else if data/s/read(\&data)?/read(\&data)? + 1/'
    reject '/else if data/s/read(\&data)?/read(\&prior)?/'
    reject '/else if data/s/row.option/row.unknown/'
    reject '/else if data/s/row.option/true/'
    reject '/else if data/s/read(\&data)?/missing(\&data)?/'
    reject '/else if read/s/== read(\&data)?/== read(\&data)??/'
    reject '/else if read/s/== read(\&data)?/== read(\&data)/'
    reject '/else if read/s/== read(\&data)?/== read(\&prior)?/'
    reject '/^fn choose/s/uses io,alloc/uses alloc/'
    reject 's/let room =/let nested = if mode == 9 { false } else if read(\&data)? == 0 { true } else { false }; let room =/'
    sed 's/bytes.len() == 0 || bytes\[0\]/bytes[1]/' "$tmp/source" > "$tmp/bad"
    build "$tmp/bad"
    rc=0
    "$tmp/run" > "$tmp/trace" 2> "$tmp/reason" || rc=$?
    test "$rc" = 101 && grep -q 'Makoto runtime check failed' "$tmp/reason" && test "$(cat "$tmp/trace")" = x || exit 1
done
echo 'Else-if propagation passed six outcomes, three cleanups, 12 refusals and a selected bounds trap.'
