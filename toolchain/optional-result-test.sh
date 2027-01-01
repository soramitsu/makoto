#!/bin/sh
# A successful lookup owns either no bytes or one vector. Returning the
# result moves the owner. Pattern bindings only borrow it inside the arm.
set -eu
seed=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-optional-result.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/input" <<'EOF'
fn lookup(n: usize) -> Result<Option<Vec<u8>>, AllocError> uses alloc
    ensures match result {
        Ok(Some(v)) => Map::empty().insert(b"k", b"ab").get(b"k") == Some(v@),
        Ok(None) => n == 1,
        Err(_) => n == 0,
    }
    ensures match result { Err(_) => true, Ok(None) => true, Ok(Some(_)) => n == 2 }
{
    if n == 0 { return Err(AllocError {}); }
    if n == 1 { return Ok(None); }
    let mut bytes: Vec<u8> = vec_new();
    if !vec_try_reserve(&mut bytes, 2) { return Err(AllocError {}); }
    vec_push(&mut bytes, 97);
    vec_push(&mut bytes, 98);
    Ok(Some(bytes))
}
fn relay(n: usize) -> Result<Option<Vec<u8> >, AllocError> uses alloc {
    let a = lookup(n);
    a
}
fn check(n: usize) -> Result<(), AllocError> uses alloc {
    let answer: Option<Vec<u8>> = lookup(n)?;
    match answer {
        Some(bytes) => { assert n == 2; assert bytes.len() == 2; assert bytes[1] == 98; }
        None => { assert n == 1; }
    }
    Ok(())
}
fn main() uses alloc {
    let failure = check(0);
    match failure { Err(_) => {}, Ok(_) => { assert false; } }
    let miss = check(1);
    match miss { Ok(_) => {}, Err(_) => { assert false; } }
    let hit = check(2);
    match hit { Ok(_) => {}, Err(_) => { assert false; } }
    let refused = relay(0);
    match refused { Err(reason) => {}, Ok(_) => { assert false; } }
    let a = relay(2);
    match a {
        Ok(v) => {
            match v { Some(x) => { assert x[0] == 97; }, None => { assert false; } }
        }
        Err(_) => { assert false; }
    }
}
EOF
reject() {
    sed "$1" "$tmp/input" > "$tmp/bad"
    if cmp -s "$tmp/bad" "$tmp/input"; then exit 1; fi
    code=0
    "$tool" < "$tmp/bad" > "$tmp/rejected.c" 2> "$tmp/error" || code=$?
    if [ "$code" != 1 ]; then
        echo "unexpected status $code for $1" >&2
        exit 1
    fi
}
for tool in "$seed" "$checked"; do
    "$tool" < "$tmp/input" > "$tmp/program.c"
    "${CC:-cc}" -std=c11 -Werror=return-type "$tmp/program.c" -o "$tmp/demo"
    "$tmp/demo"
    reject '/Ok(Some(v)) =>/d'
    reject '/Ok(None) => n/d'
    reject '/Err(_) => n/d'
    reject 's/Ok(Some(v)) =>/Ok(Some(n)) =>/'
    reject 's/Ok(Some(v)) =>/Ok(Some(_)) =>/'
    reject 's/Ok(Some(v)) =>/Ok(Some(result)) =>/'
    reject 's/Some(v@)/Some(n@)/'
    reject 's/n == 1,/v.len() == 1,/'
    reject 's/n == 0,/v.len() == 0,/'
    reject 's/Ok(None) => n/Ok(Some(w)) => n/'
    reject 's/Ok(Some(_)) => n/Ok(None) => n/'
    reject 's/Ok(Some(_)) => n/Err(_) => n/'
    reject 's/Ok(Some(_)) => n/Ok(_) => n/'
    reject 's/Ok(Some(_)) => n/Ok(Some(_), _) => n/'
    reject 's/n == 2 }/n == 2, Err(_) => true }/'
    reject 's/Ok(None) => n/Ok(Bogus) => n/'
    reject 's/Ok(None) => n/Ok(None) => 42, Err(_) => n/'
    reject 's/Ok(Some(bytes))/Ok(bytes)/'
    reject 's/Ok(Some(bytes))/Ok(Some(97))/'
    reject 's/Ok(Some(bytes))/Ok(Some(\&bytes))/'
    reject 's/Ok(Some(bytes))/Ok(Some(vec_new()))/'
    reject 's/Ok(None)/Ok(Some(None))/'
    reject 's/return Err(AllocError {})/return Err(2i64)/'
    reject 's/Result<Option<Vec<u8>>, AllocError>/Result<Option<Vec<u64>>, AllocError>/'
    reject 's/Result<Option<Vec<u8>>, AllocError>/Result<Option<Vec<u8>>, i64>/'
    reject 's/Result<Option<Vec<u8> >, AllocError>/Result<Option<Vec<u8>, AllocError>/'
    reject 's/Result<Option<Vec<u8>>, AllocError> uses alloc/Result<Option<Vec<u8>>, AllocError>/'
    reject 's/let a = lookup(n);/let a = lookup(n); let b = a;/'
    reject 's/let a = lookup(n);/let a = lookup(n); let a = lookup(n);/'
    reject 's/let a = relay(2);/let mut a = relay(2); a = relay(2);/'
    reject 's/let answer: Option<Vec<u8>>/let answer: Vec<u8>/'
    reject 's/let answer: Option<Vec<u8>> = lookup(n)?/let answer: Option<Vec<u8>> = lookup(n)/'
    reject 's/Result<(), AllocError>/Result<(), i64>/'
    reject 's/Ok(v) => {/Ok(v) => { let alias = v;/'
    reject 's/Some(x) => {/Some(x) => { vec_clear(\&mut x);/'
    reject 's/Some(x) => {/Some(x) => { let alias: Vec<u8> = x;/'
    reject 's/Some(x) => {/Some(x) => { let a = lookup(2);/'
    reject 's/fn main()/fn escape() -> Option<Vec<u8>> uses alloc { let a = lookup(2); match a { Ok(v) => { return v; } Err(_) => { return None; } } } fn main()/'
done
echo 'Optional vector results passed hit, miss and allocation failure paths and 21 refusal cases.'
for edit in 's/b"ab"/b"ba"/' 's/n == 1,/n == 0,/' 's/n == 0,/n == 2,/' 's/n == 2 }/n == 0 }/'; do
    sed "$edit" "$tmp/input" > "$tmp/bad"
    "$checked" < "$tmp/bad" > "$tmp/check.c"
    "${CC:-cc}" -std=c11 -Werror=return-type "$tmp/check.c" -o "$tmp/check"
    code=0
    "$tmp/check" > "$tmp/out" 2>&1 || code=$?
    if [ "$code" != 101 ]; then echo "missed trap for $edit" >&2; exit 1; fi
done
echo 'Nested result contracts passed 17 refusals and four traps.'
# A mutable binding can consume an unaliased local option exactly once.
sed 's/Some(bytes) => { assert n == 2;.* }/Some(bytes) => { let mut changed = bytes; changed[0] = 12; assert changed[0] == 12; }/' "$tmp/input" > "$tmp/move"
mv "$tmp/move" "$tmp/input"
for tool in "$seed" "$checked"; do
    "$tool" < "$tmp/input" > "$tmp/move.c"
    "${CC:-cc}" -std=c11 -Werror=return-type "$tmp/move.c" -o "$tmp/demo"
    "$tmp/demo"
    reject 's/let mut changed = bytes;/& assert bytes.len() == 2;/'
    reject 's/let mut changed = bytes;/& assert answer == None;/'
    reject 's/let mut changed = bytes;/& let mut copy = bytes;/'
    reject 's/let mut changed/let changed/'
    reject 's/let mut changed = bytes;/if n == 2 { & }/'
    reject 's/changed\[0\] = 12/changed[0] = false/'
    reject 's/changed\[0\] = 12/changed[0] = 256/'
    reject 's/changed\[0\] = 12/changed[false] = 12/'
    reject 's/changed\[0\] = 12/changed[0] = n/'
    reject 's/let mut changed = bytes;/let alias = bytes; &/'
done
sed 's/changed\[0\] = 12/changed[2] = 12/' "$tmp/input" > "$tmp/bad"
"$checked" < "$tmp/bad" > "$tmp/check.c"
"${CC:-cc}" -std=c11 -Werror=return-type "$tmp/check.c" -o "$tmp/check"
code=0
"$tmp/check" > "$tmp/out" 2>&1 || code=$?
[ "$code" = 101 ]
echo 'Owned optional bytes passed ten refusals and an index trap.'
