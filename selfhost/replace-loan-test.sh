#!/bin/sh
# The mutable argument is a disjoint incoming slice. Existing storage
# must survive the call even when also borrowed by the final argument.
set -eu
test "$#" -gt 0
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-replace-loan.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/source" <<'MKT'
fn shift(label: &[u8], live: &mut [u8], abort: bool, data: &[u8]) -> Option<Vec<u8>> uses io,alloc {
    if live.len() != 1 || data.len() != 1 || label.len() != 1 { return None; }
    print_uint(live[0] as u64);
    live[0] += 1;
    if abort { return None; }
    let mut bytes: Vec<u8> = vec_new();
    if !vec_try_reserve(&mut bytes,1) { return None; }
    vec_push(&mut bytes,data[0]+live[0]);
    Some(bytes)
}
fn reset(live: &mut [u8], data: &[u8]) -> Option<Vec<u8>> uses io,alloc {
    shift(b"b",&mut live,false,&data)
}
fn step(live: &mut [u8], label: &[u8], fail: bool) -> Option<u8> uses io,alloc {
    let mut tail: Vec<u8> = vec_new();
    if !vec_try_reserve(&mut tail,1) { return None; }
    vec_push(&mut tail,1);
    for i in 0usize..3usize {
        tail = shift(&label,&mut live,fail && i == 1,&tail)?;
    }
    if tail.len() != 1 || tail[0] != 13 { return None; }
    tail = reset(&mut live,b"Z")?;
    Some(tail[0])
}
fn main() -> u8 uses io,alloc {
    let mut trace = [0u8;1];
    if step(&mut trace,b"a",true) != None || trace[0] != 2 { return 1; }
    if step(&mut trace,b"a",false) != Some(96) || trace[0] != 6 { return 2; }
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
    test "$(cat "$tmp/trace")" = 012345
    awk '
        /^m_opt_u8 f_[0-9]+_step\(.*\) \{$/ { check=1 }
        check && / = f_[0-9]+_(shift|reset)\(/ {
            result=$2
            if (getline <= 0 || $0 != "if(!" result ".some){") exit 1
            if (getline <= 0 || $0 != "free(v_tail.data);") exit 1
            if (getline <= 0 || $0 != "return (m_opt_u8 ){0};}") exit 1
            if (getline <= 0 || $0 != "free(v_tail.data);") exit 1
            if (getline <= 0 || $0 != "v_tail = " result ".value;") exit 1
            paths++
        }
        END { if (paths != 2) exit 1 }
    ' "$tmp/client.c" || { echo 'Missing cleanup for replacement' >&2; exit 1; }
    reject '/tail = shift/s/\&mut live/\&mut tail/'
    reject '/tail = reset/s/\&mut live/\&mut tail/'
    reject '/tail = shift/s/\&mut live/\&live/'
    reject '/tail = shift/s/\&mut live/\&mut label/'
    reject '/tail = shift/s/\&mut live/\&mut live[0..1]/'
    reject '/tail = shift/s/\&tail/\&live/'
    reject '/tail = shift/s/\&tail/tail/'
    reject '/tail = shift/s/\&label/\&live/'
    reject '/tail = shift/s/\&label/\&mut label/'
    reject '/tail = shift/s/\&tail)?/\&tail)??/'
    reject '/tail = shift/s/\&tail)?/\&tail)/'
    reject '/tail = reset/s/b"Z"/\&live/'
    reject '/^fn step/s/uses io,alloc/uses alloc/'
    reject '/^fn step/s/uses io,alloc/uses io/'
done
echo 'Disjoint reborrow passed failure and transfer cleanup, exact mutation order and 14 refusals.'
