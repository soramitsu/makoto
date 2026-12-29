#!/bin/sh
# The inner call returns a word. A failure must release the earlier
# vector and skip the outer allocation. A successful return moves only
# the fresh outer buffer, including when the outer call returns None.
set -eu
test "$#" -gt 0
ulimit -c 0
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-tail-argument.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/source" <<'MKT'
fn replays(log: &[u8]) -> Option<u64> uses io {
    print_str("i");
    if log.len() == 0 { return None; }
    Some(log[0] as u64)
}
fn digits(n: u64) -> Option<Vec<u8>> uses io,alloc {
    print_str("o");
    if n == 66 { return None; }
    let mut out: Vec<u8> = vec_new();
    if !vec_try_reserve(&mut out,1) { return None; }
    vec_push(&mut out,n as u8);
    Some(out)
}
fn consumer(log: &[u8]) -> Option<Vec<u8>> uses io,alloc {
    let mut id: Vec<u8> = vec_new();
    if !vec_try_reserve(&mut id,1) { return None; }
    vec_push(&mut id,65);
    if id[0] != 65 { return None; }
    digits(replays(&log)?)
}
fn actual(log: &[u8]) -> Option<u8> uses io,alloc {
    let data = consumer(&log)?;
    if data.len() != 1 { return None; }
    Some(data[0])
}
fn scalar(data: &[u8]) -> Option<usize> {
    if data.len() == 0 { return None; }
    Some(data.len())
}
fn passthrough(n: usize) -> Option<usize> {
    Some(n)
}
fn named(input: Option<usize>) -> Option<usize> {
    passthrough(input?)
}
fn main() -> u8 uses io,alloc {
    if actual(b"") != None { return 1; }
    if actual(b"B") != None { return 2; }
    if actual(b"A") != Some(65) { return 3; }
    if named(None) != None || named(Some(9)) != Some(9) { return 4; }
    0
}
MKT
reject() {
    sed "$1" "$tmp/source" > "$tmp/bad"
    if cmp -s "$tmp/source" "$tmp/bad"; then echo "Missing control for $1" >&2; exit 1; fi
    rc=0
    "$tool" < "$tmp/bad" > "$tmp/reject.c" 2> "$tmp/err" || rc=$?
    test "$rc" = 1 && grep -q 'unsupported or invalid' "$tmp/err" || {
        echo "Expected refusal for $1" >&2; exit 1;
    }
}
for tool do
    "$tool" < "$tmp/source" > "$tmp/client.c"
    set -- -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all; fi
    "${CC:-cc}" "$@" "$tmp/client.c" -o "$tmp/run"
    "$tmp/run" > "$tmp/order"
    test "$(cat "$tmp/order")" = iioio
    awk '
        / = f_[0-9]+_replays\(/ {
            if (getline <= 0 || $0 !~ /^if\(!t[0-9_]+\.some\)\{$/) exit 1
            if (getline <= 0 || $0 != "free(v_id.data);") exit 1
            if (getline <= 0 || $0 != "return (m_vec_outcome ){0};}") exit 1
            inner++
        }
        / = f_[0-9]+_digits\(/ {
            result=$2
            if (getline <= 0 || $0 != "free(v_id.data);") exit 1
            if (getline <= 0 || $0 != "return " result ";") exit 1
            outer++
        }
        END { if (inner != 1 || outer != 1) exit 1 }
    ' "$tmp/client.c" || { echo 'Bad transfer or failed tail argument cleanup' >&2; exit 1; }
    reject 's/digits(replays/digits(scalar/'
    reject 's/digits(replays/digits(unknown/'
    reject 's/digits(replays(\&log)?)/digits(replays(\&log))/'
    reject 's/digits(replays(\&log)?)/digits(replays(\&log)??)/'
    reject 's/digits(replays(\&log)?)/digits(replays(\&log)? + 1)/'
    reject 's/digits(replays(\&log)?)/digits(replays(\&mut log)?)/'
    reject 's/digits(replays(\&log)?)/digits(replays(\&log)?,0)/'
    reject 's/digits(replays(\&log)?)/let saved = digits(replays(\&log)?); saved/'
    reject 's/digits(replays(\&log)?)/return digits(replays(\&log)?);/'
    reject 's/digits(replays(\&log)?)/if true { digits(replays(\&log)?) } else { None }/'
    reject 's/passthrough(input?)/passthrough(input? + 1)/'
    reject '/^fn consumer/s/ uses io,alloc/ uses alloc/'
    reject 's/fn main()/fn bad(x: Option<usize>) -> usize { passthrough(x?) } fn main()/'
done
echo 'Tail propagation passed cleanup, return transfer, exact order and thirteen refusals.'

