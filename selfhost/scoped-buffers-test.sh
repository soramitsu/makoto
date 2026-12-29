#!/bin/sh
# The locals of a selected initializer are live only until its fresh result
# is transferred. A failed call or guard must also release earlier owners.
set -eu
test "$#" -gt 0
ulimit -c 0
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-scoped-buffers.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/source" <<'MKT'
fn raw(n: u8, fail: u8) -> Option<Vec<u8>> uses io,alloc {
    print_uint(n as u64);
    if n == fail { return None; }
    let mut bytes: Vec<u8> = vec_new();
    if !vec_try_reserve(&mut bytes,1) { return None; }
    vec_push(&mut bytes,n);
    Some(bytes)
}
fn finish(first: &[u8], second: &[u8], fail: u8) -> Option<Vec<u8>> uses io,alloc {
    if first.len() != 1 || second.len() != 1 { return None; }
    raw(first[0]+second[0]+1,fail)
}
fn choose(mode: u8, fail: u8, at: usize) -> Option<u8> uses io,alloc {
    let keep = raw(9,fail)?;
    let answer = if mode == 1 { raw(7,fail)? } else if mode == 2 {
        let left = raw(1,fail)?;
        let right = raw(2,fail)?;
        if left[at] != 1 || right[0] != 2 || fail == 3 { return None; }
        finish(&left,&right,fail)?
    } else { raw(6,fail)? };
    Some(answer[0]+keep[0])
}
fn main() -> u8 uses io,alloc {
    if choose(1,0,1) != Some(16) { return 1; }
    if choose(3,0,1) != Some(15) { return 2; }
    if choose(2,1,1) != None { return 3; }
    if choose(2,2,1) != None { return 4; }
    if choose(2,3,0) != None { return 5; }
    if choose(2,4,0) != None { return 6; }
    if choose(2,0,0) != Some(13) { return 7; }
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
    "$tmp/run" > "$tmp/out"
    test "$(cat "$tmp/out")" = 97969191291291249124
    awk '
        /^m_opt_u8 f_[0-9]+_choose\(.*\) \{$/ { check=1 }
        /^m_u8 f_main\(/ { check=0 }
        check && /^free\(v_keep.data\);$/ { order=order "K" }
        check && /^free\(v_left.data\);$/ { order=order "L" }
        check && /^free\(v_right.data\);$/ { order=order "R" }
        check && /^free\(v_answer.data\);$/ { order=order "A" }
        check && /^v_answer = / { order=order "=" }
        check && /^return / { order=order "|" }
        END { if (order != "|K|=K|KL|KLR|KLR|=LRK|=KA|") {
            print "Unexpected branch cleanup sequence",order; exit 1
        } }
    ' "$tmp/client.c"
    reject 's/let left =/let mut left =/'
    reject 's/let left =/let _ =/'
    reject 's/left/answer/g'
    reject 's/right/keep/g'
    reject 's/right/left/g'
    reject 's/let right = raw(2,fail)?;/let right = left;/'
    reject 's/let left = raw(1,fail)?;/let left = raw(1,fail);/'
    reject 's/let right = raw(2,fail)?;/let right = raw(2,fail)??;/'
    reject '/fail == 3/s/return None;/return Some(0);/'
    reject 's/if left\[at\]/if missing[at]/'
    reject 's/finish(\&left,\&right,fail)?/left/'
    reject 's/finish(\&left,\&right,fail)?/finish(\&left,\&right,fail)/'
    reject 's/finish(\&left,\&right,fail)?/finish(\&mut left,\&right,fail)?/'
    reject 's/answer\[0\]+keep/answer[0]+left/'
    reject '/^fn choose/s/ uses io,alloc/ uses io/'
    sed 's/choose(2,0,0)/choose(2,0,1)/' "$tmp/source" > "$tmp/bad"
    build "$tmp/bad"
    rc=0
    "$tmp/run" > "$tmp/out" 2>&1 || rc=$?
    test "$rc" = 101 && grep -q 'Makoto runtime check failed' "$tmp/out" || {
        echo 'Expected selected guard bounds trap' >&2; exit 1;
    }
done
echo 'Scoped buffers passed seven outcomes, cleanup order, 15 refusals and a selected bounds trap.'
