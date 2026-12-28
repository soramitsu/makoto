#!/bin/sh
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-empty-word-field.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Empty word field failed ($1)" >&2; exit 1; }
cat > "$tmp/main" <<'MKT'
struct Empty {
    bytes: Vec<u8>,
    spans: Vec<usize>,
    tags: Vec<usize>,
    used: usize,
}
fn vacant() -> Empty {
    Empty { bytes: vec_new(), spans: vec_new(), tags: vec_new(), used: 0 }
}
fn stamp(data: &[u8]) -> Option<Empty> uses alloc {
    let mut payload: Vec<u8> = vec_new();
    let ok: bool = vec_try_reserve(&mut payload, data.len());
    if !ok { return None; }
    vec_extend_from_slice(&mut payload, &data);
    let mut ends: Vec<usize> = vec_new();
    let room: bool = vec_try_reserve(&mut ends, 1);
    if !room { return None; }
    vec_push(&mut ends, data.len());
    Some(Empty { bytes: payload, spans: ends, tags: vec_new(), used: data.len() })
}
fn main() uses io, alloc {
    let blank: Empty = vacant();
    print_uint(blank.used as u64);
    print_uint(blank.spans.len() as u64);
    print_uint(blank.tags.len() as u64);
    let formed: Option<Empty> = stamp(b"abc");
    match formed {
        Some(got) => {
            print_uint(got.used as u64);
            print_uint(got.spans[0] as u64);
            print_uint(got.tags.len() as u64);
        }
        None => print_uint(9),
    }
}
MKT
cat > "$tmp/wide" <<'MKT'
struct Events { samples: Vec<u64>, state: Vec<i64> }
fn idle() -> Events {
    Events { samples: vec_new(), state: vec_new() }
}
fn main() uses io, alloc {
    let blank: Events = idle();
    print_uint(blank.samples.len() as u64);
    print_uint(blank.state.len() as u64);
}
MKT
link() {
    set -- -std=c11 -pthread -Werror=return-type "$@"
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/client.c" -o "$tmp/client"
}
for tool in "$regular" "$checked"; do
    "$tool" < "$tmp/main" > "$tmp/client.c" || fail compile
    link
    [ "$("$tmp/client")" = 000330 ] || fail client
    "$tool" < "$tmp/wide" > "$tmp/client.c" || fail wide
    link
    [ "$("$tmp/client")" = 00 ] || fail "wide fields"
done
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
reject nonempty 's/spans: vec_new()/spans: vec_new(1)/'
reject malformed 's/tags: vec_new()/tags: vec_new/'
reject unexpected 's/spans: vec_new()/spans: vec_new() + 1/'
reject unknown 's/spans: vec_new()/spans: another()/'
reject scalar 's/used: 0/used: vec_new()/'
reject duplicate 's/spans: vec_new()/tags: vec_new()/'
reject reuse 's/tags: vec_new(), used: data.len()/tags: ends, used: data.len()/'
reject moved-type 's/spans: ends/spans: payload/'
reject hidden-growth 's/fn stamp(data: \&\[u8\]) -> Option<Empty> uses alloc/fn stamp(data: \&[u8]) -> Option<Empty>/'
reject borrowed 's/spans: ends/spans: \&ends/'
echo "Empty word fields passed both modes, three vector types and $n refusals."
