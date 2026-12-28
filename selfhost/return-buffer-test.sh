#!/bin/sh
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-return-buffer.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Returning buffer failed ($1)" >&2; exit 1; }
cat > "$tmp/main" <<'MKT'
struct Bucket { body: Vec<u8>, loaded: bool }
fn collect(d: &mut Bucket, n: usize) -> i64
    uses alloc
    ensures result == 0 ==> d.loaded && d.body.len() == n
{
    let mut body: Vec<u8> = vec_new();
    let reserved: bool = vec_try_reserve(&mut body, n);
    if !reserved { return -1; }
    let mut loops: usize = 0;
    while loops <= n
        decreases n + 1 - loops
    {
        loops = loops + 1;
        if body.len() == n {
            d.body = body;
            d.loaded = true;
            return 0;
        }
        vec_push(&mut body, 65);
    }
    -2
}
fn main() uses io, alloc {
    let mut b: Bucket = Bucket { body: vec_new(), loaded: false };
    let ok: bool = vec_try_reserve(&mut b.body, 6);
    assert ok;
    vec_extend_from_slice(&mut b.body, b"stale!");
    let rc: i64 = collect(&mut b, 4);
    print_int(rc);
    print_bytes(&b.body);
    print_bool(b.loaded);
}
MKT
monitor="${MONITOR_FILE:-$(dirname "$0")/maintainer/record-transfer-test.sh}"
awk '/^#define _DARWIN_C_SOURCE$/{p=1} /^C$/{exit} p{print}' "$monitor" > "$tmp/monitor.c"
[ -s "$tmp/monitor.c" ] || fail monitor
link() {
    set -- -std=c11 -pthread -Werror=return-type
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/monitor.c" -o "$tmp/client"
}
sed 's/, 4);/, 0);/' "$tmp/main" > "$tmp/empty"
sed '/let mut body:/,/if !reserved/d
      s/if body.len() == n {/if loops > 0 { let mut body: Vec<u8> = vec_new(); let reserved: bool = vec_try_reserve(\&mut body, 4); if !reserved { return -1; } vec_extend_from_slice(\&mut body, b"AAAA");/
      /vec_push(/d' "$tmp/main" > "$tmp/branch"
for tool in "$regular" "$checked"; do
    for path in main branch empty; do
        "$tool" < "$tmp/$path" > "$tmp/client.c" || fail "compile $path"
        link
        expected=0AAAAtrue
        if [ "$path" = empty ]; then expected=0true; fi
        out=$("$tmp/client") || fail "cleanup $path"
        [ "$out" = "$expected" ] || fail "output $path"
    done
done
sed 's/d.body.len() == n/d.body.len() == n + 1/' "$tmp/main" > "$tmp/trap"
"$checked" < "$tmp/trap" > "$tmp/client.c" || fail contract
link
rc=0
"$tmp/client" > "$tmp/output" 2> "$tmp/diag" || rc=$?
[ "$rc" -eq 101 ] || fail "missed postcondition"
n=0
reject() {
    sed "$2" "$tmp/main" > "$tmp/bad"
    if cmp -s "$tmp/main" "$tmp/bad"; then fail "unchanged $1"; fi
    for tool in "$regular" "$checked"; do
        if "$tool" < "$tmp/bad" > "$tmp/client.c" 2> "$tmp/diag"; then fail "$1"; fi
        grep -q 'unsupported or invalid' "$tmp/diag" || fail "diagnostic $1"
    done
    n=$((n+1))
}
reject repeat 's/d.loaded = true;/d.body = body;/'
reject moved 's/d.loaded = true;/d.loaded = body.len() == n;/'
reject read-return 's/return 0;/return body.len() as i64;/'
reject no-return 's/return 0;/d.loaded = true;/'
reject hidden 's/return 0;/if d.loaded { return 0; }/'
reject early 's/return 0;/if d.loaded { continue; } return 0;/'
reject skipped 's/return 0;/if d.loaded { break; } return 0;/'
reject borrow 's/d.body = body;/d.body = \&body;/'
reject absent 's/d.body = body;/d.extra = body;/'
reject scalar 's/d.body = body;/d.loaded = body;/'
reject shared 's/fn collect(d: \&mut Bucket/fn collect(d: \&Bucket/;s/collect(\&mut b/collect(\&b/;s/d.loaded = true;/assert true;/'
echo "Returned buffers passed both modes, heap accounting, one checked trap and $n refusals."
