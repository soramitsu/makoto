#!/bin/sh
# Exercise a terminal move of both components and a whole-owner relay.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-pair-owner.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/main" <<'EOF'
struct Key { code: usize, data: Vec<u8> }
type Entry = (Key, Vec<u8>);
fn build(n: usize) -> Entry uses alloc {
    let mut content: Vec<u8> = vec_new();
    assert vec_try_reserve(&mut content, 1);
    vec_push(&mut content, 17);
    let key = Key { code: n, data: vec_new() };
    (key, content)
}
fn relay() -> Entry uses alloc {
    let a = build(5);
    a
}
fn main() uses alloc {
    let e = relay();
    assert e.1.len() == 1;
    assert e.0.code == 5;
}
EOF
refuse() {
    sed "$1" "$tmp/main" > "$tmp/bad"
    if cmp -s "$tmp/main" "$tmp/bad"; then exit 1; fi
    code=0
    "$compiler" < "$tmp/bad" > "$tmp/bad.c" 2> "$tmp/err" || code=$?
    if [ "$code" != 1 ]; then
        echo "unexpected compiler status $code for $1" >&2
        exit 1
    fi
}
for compiler in "$@"; do
    "$compiler" < "$tmp/main" > "$tmp/check.c"
    "${CC:-cc}" -std=c11 -Werror=return-type "$tmp/check.c" -o "$tmp/run"
    "$tmp/run"
    refuse 's/(key, content)/(content, key)/'
    refuse 's/(key, content)/(key, \&content)/'
    refuse 's/(key, content)/(key, 1)/'
    refuse 's/(key, content)/(key, key)/'
    refuse 's/(key, content)/let t: Entry = (key, content); t/'
    refuse 's/(key, content)/if true { (key, content) } else { (key, content) }/'
    refuse 's/fn relay() -> Entry uses alloc/fn relay() -> Entry/'
    refuse 's/let e = relay();/let e = relay(); let x = e;/'
    refuse 's/let e = relay();/let e = relay(); let x = e.0;/'
    refuse 's/let e = relay();/let e = relay(); let x = e.1;/'
    refuse 's/let e = relay();/let e = relay(); let x = e.0.data;/'
    refuse 's/let e = relay();/let e = relay(); let x = relay().1;/'
    refuse 's/let e = relay();/let e = relay(); let x = Some(e);/'
    refuse 's/let e = relay();/let e = relay(); let x: Option<Entry> = None;/'
    refuse 's/let e = relay();/let e = relay(); let e = relay();/'
    refuse 's/let e = relay();/let e = relay(); vec_clear(\&mut e.1);/'
    refuse 's/let e = relay();/let e = relay(); relay();/'
    refuse 's/e.1.len()/e.1.len(1)/'
    refuse 's/e.1.len()/e.0.len()/'
    refuse 's/e.0.code/e.1.code/'
    refuse 's/e.0.code/e.2.code/'
    refuse 's/let e = relay();/let e = relay(); let mut x = relay(); x = e;/'
    refuse 's/fn main()/fn copy(x: Entry) -> Entry uses alloc { x } fn main()/'
    refuse 's/Entry = (Key, Vec<u8>)/Entry = (Key, Vec<u64>)/'
done
echo 'Owned record and byte-vector pairs passed two transfers, scalar projections and 24 refusals.'
