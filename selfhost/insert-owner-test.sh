#!/bin/sh
# Move a key and its value through a pair on the insertion path.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-insert-owner.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/main" <<'EOF'
struct Table { buckets: [Vec<(Key, Vec<u8>)>; 4] }
struct Key { code: usize, data: Vec<u8> }
type Entry = (Key, Vec<u8>);
struct Index { buckets: [Vec<Entry>; 2], used: usize }
fn table() -> Table {
    let m: Table = Table { buckets: [vec_new(), vec_new(), vec_new(), vec_new()] };
    m
}
fn make_key(n: usize) -> Key uses alloc {
    let mut data: Vec<u8> = vec_new();
    assert vec_try_reserve(&mut data, 1);
    vec_push(&mut data, 89);
    Key { code: n, data: data }
}
fn build(n: usize) -> Entry uses alloc {
    let mut content: Vec<u8> = vec_new();
    assert vec_try_reserve(&mut content, 1);
    vec_push(&mut content, 17);
    let key = make_key(n);
    (key, content)
}
fn payload(bytes: &[u8]) -> u8 { bytes[0] }
fn append(chain: &mut Vec<Entry>, entry: Entry) -> bool uses alloc
    ensures entry.0.code > 0
{
    let mut count: usize = 1;
    if entry.0.code == 42 { count = 18446744073709551615; }
    if !vec_try_reserve(&mut chain, count) { return false; }
    vec_push(&mut chain, entry);
    true
}
fn put(t: &mut Table, key: Key, value: Vec<u8>) -> Result<Option<Vec<u8>>, AllocError> uses alloc
    requires key.data.len() == 1
    ensures value.len() == 1 && key.data.len() == 1
{
    if key.code == 0 { return Err(AllocError {}); }
    let stored = append(&mut t.buckets[2], (key, value));
    if !stored { return Err(AllocError {}); }
    Ok(None)
}
fn invoke(t: &mut Table, n: usize) -> Result<(), AllocError> uses alloc {
    let key = make_key(n);
    let mut bytes: Vec<u8> = vec_new();
    assert vec_try_reserve(&mut bytes, 1);
    vec_push(&mut bytes, 23);
    let reply: Option<Vec<u8>> = put(&mut t, key, bytes)?;
    match reply {
        Some(data) => { assert false; }
        None => { assert n > 0; }
    }
    Ok(())
}
fn main() uses alloc {
    let mut t = table();
    let failure = invoke(&mut t, 0);
    match failure { Err(_) => {}, Ok(_) => { assert false; } }
    let refused = invoke(&mut t, 42);
    match refused { Err(_) => {}, Ok(_) => { assert false; } }
    assert t.buckets[2].len() == 0;
    let success = invoke(&mut t, 1);
    match success { Err(_) => { assert false; }, Ok(_) => {} }
    assert t.buckets[2].len() == 1;
    assert t.buckets[2][0].0.code == 1;
    assert payload(&t.buckets[2][0].1) == 23;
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
traps() {
    sed "$1" "$tmp/main" > "$tmp/bad"
    "$compiler" < "$tmp/bad" > "$tmp/bad.c"
    "${CC:-cc}" -std=c11 -Werror=return-type "$tmp/bad.c" -o "$tmp/bad-run"
    code=0
    "$tmp/bad-run" > "$tmp/out" 2> "$tmp/err" || code=$?
    if [ "$code" != 101 ]; then
        echo "missing trap for $1" >&2
        exit 1
    fi
}
for compiler in "$@"; do
    "$compiler" < "$tmp/main" > "$tmp/check.c"
    "${CC:-cc}" -std=c11 -Werror=return-type "$tmp/check.c" -o "$tmp/run"
    "$tmp/run"
    refuse 's/put(\&mut t, key, bytes)/put(\&mut t, key, bytes)?; assert key.code == 0; let other: Option<Vec<u8>> = put(\&mut t, key, bytes)/'
    refuse 's/put(\&mut t, key, bytes)?;/& assert bytes.len() == 0;/'
    refuse 's/put(\&mut t, key, bytes)?;/& assert key.code == n;/'
    refuse 's/let stored = append(\&mut t.buckets\[2\], (key, value));/& assert key.code == 1;/'
    refuse 's/let stored = append(\&mut t.buckets\[2\], (key, value));/& assert value.len() == 1;/'
    refuse 's/put(\&mut t, key, bytes)/put(\&mut t, \&key, bytes)/'
    refuse 's/put(\&mut t, key, bytes)/put(\&mut t, key, \&bytes)/'
    refuse 's/put(\&mut t, key, bytes)/put(\&mut t, bytes, key)/'
    refuse 's/put(\&mut t, key, bytes)/put(\&mut t, key, key)/'
    refuse 's/put(\&mut t, key, bytes)/put(\&mut t, key, key.data)/'
    refuse 's/put(\&mut t, key, bytes)/put(\&mut t, key, bytes, bytes)/'
    refuse 's/put(\&mut t, key, bytes)/put(\&mut t, key)/'
    refuse 's/put(\&mut t, key, bytes)/put(\&t, key, bytes)/'
    refuse 's/put(t: \&mut Table/put(t: \&Table/'
    refuse 's/put(t: \&mut Table, key: Key/put(t: \&mut Table, key: \&Key/'
    refuse 's/value: Vec<u8>)/value: Vec<u8>, extra: usize)/'
    refuse 's/(key, value)/(value, key)/'
    refuse 's/(key, value)/(key, key)/'
    refuse 's/(key, value)/(\&key, value)/'
    refuse 's/(key, value)/(key, \&mut value)/'
    refuse 's/(key, value)/(key, value, value)/'
    refuse 's/(key, value)/(key.data, value)/'
    refuse 's/(key, value)/(key, key.data)/'
    refuse 's/(key, value)/(key, vec_new())/'
done
compiler=$2
traps 's/ensures entry.0.code > 0/ensures entry.0.code == 42/'
traps 's/ensures value.len() == 1/ensures value.len() == 2/'
traps 's/requires key.data.len() == 1/requires key.data.len() == 2/'
echo 'Key and vector transfers passed insertion, early return, failed allocation, 24 refusals and three traps.'
sed '/^fn put(/i\
fn pick(n: usize) -> Option<usize> { if n == 1 { return Some(2); } None }
    /^    let stored = append/,/^    Ok(None)/c\
    match pick(key.code) {\
        Some(i) => {\
            let stored = append(&mut t.buckets[i], (key, value));\
            if !stored { return Err(AllocError {}); }\
            Ok(None)\
        }\
        None => {\
            let backup = append(&mut t.buckets[2], (key, value));\
            if !backup { return Err(AllocError {}); }\
            Ok(None)\
        }\
    }
' "$tmp/main" > "$tmp/arms"
mv "$tmp/arms" "$tmp/main"
for compiler in "$@"; do
    "$compiler" < "$tmp/main" > "$tmp/check.c"
    "${CC:-cc}" -std=c11 -Werror=return-type "$tmp/check.c" -o "$tmp/run"
    "$tmp/run"
    refuse '/let stored =/s/$/ assert key.code > 0;/'
    refuse '/let stored =/s/$/ assert value.len() > 0;/'
    refuse '/let backup =/s/$/ assert key.code > 0;/'
    refuse '/let backup =/s/$/ assert value.len() > 0;/'
    refuse '/let backup =/s/$/ let extra = append(\&mut t.buckets[2], (key, value));/'
    refuse '/let stored =/s/$/ let extra = append(\&mut t.buckets[2], (key, value));/'
    refuse 's/let backup = append(.*);/while append(\&mut t.buckets[2], (key, value)) { return Ok(None); } let backup = true;/'
    refuse 's/let stored = append(.*);/while i > 0 { & return Ok(None); } let stored = true;/'
done
traps 's/ensures value.len() == 1/ensures value.len() == 2/'
echo 'Transfers across terminal match arms passed eight refusals and a checked trap.'
