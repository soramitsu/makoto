#!/bin/sh
# Discriminant tests leave a non-Copy, scalar-only local intact. A
# successful call can transfer an inline array record to an unwrapped
# local. The other arm must leave the enclosing function on error.
set -eu
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-option-local.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
ulimit -c 0
cat > "$work/source" <<'MKT'
struct Info { length: u64, data: [u8; 4] }
struct Span { start: usize, end: usize }
fn info(valid: bool) -> Result<Info, i64> uses alloc {
    if !valid { return Err(-5); }
    let mut data = [0u8;4];
    data[1] = 39;
    Ok(Info { length: 4, data: data })
}
fn transfer(valid: bool) -> Option<usize> uses alloc {
    let value = match info(valid) { Ok(item) => item, Err(_) => { return None; }, };
    if value.length != 4 || value.data[1] != 39 { return None; }
    Some(4)
}
fn locate(limit: usize, unique: bool) -> Option<Span> {
    let mut hit: Option<Span> = None;
    let mut i = 0usize;
    while i < limit
        decreases limit - i
    {
        match hit {
            Some(_) => { return None; },
            None => { hit = Some(Span { start: i, end: i+1 }); },
        }
        if !unique { return hit; }
        i += 1;
    }
    hit
}
fn read(limit: usize, unique: bool) -> Option<usize> {
    let span = locate(limit, unique)?;
    if span.start != 0 { return None; }
    Some(span.end)
}
fn main() -> u8 uses alloc {
    if transfer(true) != Some(4usize) || transfer(false) != None { return 1; }
    if read(0, false) != None || read(2, true) != None { return 2; }
    if read(2, false) != Some(1usize) || read(1, true) != Some(1usize) { return 3; }
    0
}
MKT
build() {
    "$tool" < "$work/source" > "$work/out.c"
    set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/out.c" -o "$work/out"
    "$work/out"
}
reject() {
    sed "$1" "$work/source" > "$work/bad"
    if cmp -s "$work/source" "$work/bad"; then exit 1; fi
    rc=0
    "$tool" < "$work/bad" > "$work/bad.c" 2> "$work/error" || rc=$?
    test "$rc" = 1
    grep -q 'unsupported or invalid' "$work/error"
}
test "$#" -gt 0
for tool do
    build
    reject 's/Ok(item) => item/Ok(item) => valid/'
    reject 's/Ok(item) => item/Ok(_) => _/'
    reject 's/Err(_) => { return None; }/Err(_) => {}/'
    reject 's/Err(_) => { return None; }/Err(_) => { return Some(false); }/'
    reject 's/match info(valid)/match info(7)/'
    reject 's/Some(_) =>/Some(42) =>/'
    reject 's/Some(_) =>/None =>/'
    reject 's/return hit;/return unique;/'
    reject 's/end: i+1/end: unique/'
done
echo 'Checked optional record returns, inline array transfer and nine invalid edits.'
