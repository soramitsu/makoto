#!/bin/sh
# A scalar scrutinee and the selected producer run once. The wildcard
# must return before touching a producer or the uninitialized binding.
set -eu
test "$#" -gt 0
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-match-buffer.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/source" <<'MKT'
fn produce(n: u8, fail: bool) -> Option<Vec<u8>> uses io,alloc {
    print_uint(n as u64);
    if fail { return None; }
    let mut bytes: Vec<u8> = vec_new();
    let room = vec_try_reserve(&mut bytes,1);
    if !room { return None; }
    vec_push(&mut bytes,n);
    Some(bytes)
}
fn is_ok(ok: bool) -> Option<bool> { Some(ok) }
fn select(i: usize) -> usize uses io { print_str("m"); i }
fn choose(i: usize, fail: bool) -> Option<u8> uses io,alloc {
    let prior = produce(9,false)?;
    let text = match select(i) {
        4 => produce(1,fail)?,
        5 => produce(2,fail)?,
        _ => { return None; },
    };
    if text.len() == 0 || prior.len() == 0 || prior[0] != 9 { return None; }
    Some(text[0])
}
fn main() -> u8 uses io,alloc {
    if choose(4,false) != Some(1) { return 1; }
    if choose(4,true) != None { return 2; }
    if choose(5,false) != Some(2) { return 3; }
    if choose(5,true) != None { return 4; }
    if choose(7,false) != None { return 5; }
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
    test "$(cat "$tmp/trace")" = 9m19m19m29m29m
    awk '
        / = f_[0-9]+_select\(/ { reading=1 }
        /^m_vec v_text = / { reading=0 }
        reading && /^free\(v_prior.data\);$/ { released++ }
        reading && /^free\(v_text.data\);$/ { exit 1 }
        reading && /^return \(m_opt_u8 \)\{0\};/ { failures++ }
        reading && /^t[0-9_]+ = t[0-9_]+.value;$/ { transferred++ }
        END { if (released != 3 || failures != 3 || transferred != 2) exit 1 }
    ' "$tmp/client.c" || { echo 'Missing cleanup or selected-arm transfer' >&2; exit 1; }
    reject 's/match select(i)/match select(i) + 1/'
    reject 's/match select(i)/match select(false)/'
    reject 's/match select(i)/match unknown(i)/'
    reject 's/match select(i)/match is_ok(true)/'
    reject 's/5 =>/4 =>/'
    reject 's/5 =>/true =>/'
    reject '/_ =>/d'
    reject 's/4 =>/_ =>/'
    reject 's/produce(1,fail)?/produce(1,fail)/'
    reject 's/produce(2,fail)?/produce(2,fail)??/'
    reject 's/produce(2,fail)?/unknown(2,fail)?/'
    reject 's/produce(2,fail)?/prior/'
    reject 's/produce(2,fail)?/Some(prior)?/'
    reject 's/produce(2,fail)?/is_ok(true)?/'
    reject 's/produce(2,fail)?/produce(false,fail)?/'
    reject 's/let text = match/let mut text = match/'
    reject '/_ =>/s/return None;/return Some(2);/'
    reject '/_ =>/s/return None;/None/'
    reject '/^fn choose/s/uses io,alloc/uses io/'
    reject '/^fn choose/s/uses io,alloc/uses alloc/'
done
echo 'Direct scalar match buffer passed five paths, both transfers, three cleanups and 20 refusals.'
