#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-checked-propagation.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Checked propagation check failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$work/test.c" || fail "$2"
    cc -std=c11 -Werror=return-type -O1 "$work/test.c" -o "$work/test"
}
mutate() {
    sed "$1" "$work/main.mkt" > "$work/bad.mkt"
    if cmp -s "$work/main.mkt" "$work/bad.mkt"; then fail "$1 absent"; fi
}
reject() {
    mutate "$1"
    rc=0
    "$checked" < "$work/bad.mkt" > "$work/bad.c" 2> "$work/err" || rc=$?
    [ "$rc" -eq 1 ] || fail "$1"
}
run() {
    for compiler in "$seed" "$checked"; do
        build "$compiler" "$work/main.mkt"
        "$work/test"
    done
}
trap101() {
    mutate "$1"
    build "$checked" "$work/bad.mkt"
    rc=0
    "$work/test" 2> "$work/err" || rc=$?
    [ "$rc" -eq 101 ] || fail "$1"
}
cat > "$work/main.mkt" <<'MKT'
mod buffer;
fn main() uses alloc {
    let mut v: Vec<u8> = vec_new();
    let ok: Result<(), AllocError> = buffer::fill(&mut v, 3);
    assert is_ok(ok);
    assert v.len() == 1 && v[0] == 9;
    let rejected: Result<(), AllocError> = buffer::fill(&mut v, 18446744073709551615);
    assert is_err(rejected);
    assert v.len() == 1 && v[0] == 9;
}
#file buffer
fn reserve(v: &mut Vec<u8>, n: usize) -> Result<(), AllocError>
    uses alloc
    ensures is_ok(result) ==> capacity(v) >= n
{
    let room: bool = vec_try_reserve(&mut v, n);
    if !room { return Err(AllocError); }
    Ok(())
}
pub fn fill(v: &mut Vec<u8>, n: usize) -> Result<(), AllocError> {
    let r: Result<(), AllocError> = reserve(&mut v, n);
    r?;
    vec_push(&mut v, 9);
    Ok(())
}
#spec buffer
#[err_only_on_alloc_failure]
pub fn fill(v: &mut Vec<u8>, n: usize) -> Result<(), AllocError>
    uses alloc
    requires n > 0
    ensures is_err(result) ==> v@ == old(v)@
    ensures is_ok(result) ==> v@.len() == old(v)@.len() + 1;
example fill([1] => [1,9], 2) == Ok(());
example fill([1] => [1,9], 2) != Err(AllocError);
MKT
run
cc -std=c11 -Werror=return-type -DMAKOTO_TEST "$work/test.c" -o "$work/examples"
"$work/examples"
reject 's/!room/room/'
reject 's/!room/false/'
reject 's/!room/n == 0/'
reject 's/let room: bool/let mut room: bool/'
reject 's/if !room/let a: usize = n; if !room/'
reject 's/let room: bool = vec_try_reserve(.*);/let room: bool = false;/'
reject 's/    Ok(())/    Err(AllocError)/'
reject 's/    r?;/    return Err(AllocError {});/'
reject 's/err_only_on_alloc_failure/err_only_on_alloc_failure(x)/'
reject 's/\[err_only_on_alloc_failure\]/[err_only_on_alloc_failure] #[err_only_on_alloc_failure]/'
reject 's/^pub fn fill\(.*AllocError>\)$/pub partial fn fill\1/'
reject 's/capacity(v)/capacity(\&v)/'
reject 's/capacity(v)/capacity(n)/'
reject 's/Err(AllocError);$/Err(1);/'
reject 's/    uses alloc$/    uses env/'
trap101 's/capacity(v) >= n/capacity(v) < n/'
trap101 's/requires n > 0/requires n > 5/'
cat > "$work/main.mkt" <<'MKT'
mod fields;
fn main() {
    assert fields::steps(0) == 17;
    assert fields::steps(1) == 21;
    assert fields::steps(2) == 22;
    assert fields::steps(3) == 23;
}
#file fields
#[derive(Copy)]
struct Item { v: u32 }
enum Bad { Short, Invalid, Limit }
fn get(x: u32) -> Result<Item, Bad> {
    if x == 1 { return Err(Bad::Short); }
    Ok(Item { v: 17 })
}
fn take(x: u32) -> Result<u32, Bad> {
    if x == 2 { return Err(Bad::Invalid); }
    if x == 3 { return Err(Bad::Limit); }
    Ok(17)
}
fn checked(x: u32) -> Result<u32, Bad>
    ensures is_ok(result) ==> unwrap_spec(result) == 17
{
    let r: Result<Item, Bad> = get(x);
    let i: Item = r?;
    let mut y: u32 = 0;
    let n: Result<u32, Bad> = take(x);
    y = n?;
    assert i.v == y;
    get(0)?;
    n?;
    Ok(y)
}
pub fn steps(x: u32) -> u32 {
    let r: Result<u32, Bad> = checked(x);
    match r {
        Ok(value) => value,
        Err(err) => {
            if err == Bad::Short { return 21; }
            if err == Bad::Invalid { return 22; }
            23
        }
    }
}
#spec fields
pub fn steps(x: u32) -> u32
    ensures x == 0 ==> result == 17;
MKT
run
reject 's/let i: Item = r?/let i: u32 = r?/'
reject 's/y = n?/y = r?/'
reject 's/y = n?/y += n?/'
reject 's/y = n?/y = n??/'
reject 's/get(0)?;/i?;/'
reject 's/let mut y/let y/'
reject 's/let r: Result<u32, Bad> = checked(x);/let r: Result<u32, Bad> = checked(x); r?;/'
reject 's/fn checked(x: u32) -> Result<u32, Bad>/fn checked(x: u32) -> Result<u32, u32>/'
trap101 's/is_ok(result) ==> unwrap_spec(result) == 17/is_ok(result)/'
cat > "$work/main.mkt" <<'MKT'
mod model;
mod run;
fn main() {
    let mut bytes = [2u8; 3];
    ghost let original = bytes@;
    run::replace(&mut bytes);
    proof {
        if bytes[1] == 1 { assert false; }
        else if bytes[1] == 7 { assert original[1] == 2; }
        else { assert false; }
    }
    let list: [u64; 2] = [17, 256];
    assert run::first(&list) == 17;
    assert bytes[0] == 2 && bytes[1] == 7 && bytes[2] == 2;
}
#file model
// Definitions live in the specification companion.
#file run
pub fn first(values: &[u64]) -> u64 { values[0] }
pub fn replace(data: &mut [u8]) {
    ghost let image = data@;
    data[1] = 7;
    proof {
        assert forall |i in 0..3| i != 1 ==> data[i] == image[i] by {
            assert i < 3;
        };
        model::bound(4);
    }
}
#spec model
pub spec fn same(left: Seq<u8>, right: Seq<u8>) -> bool {
    left.len() == right.len() && left[0] == right[0]
}
#proof model
pub lemma bound(v: u64)
    requires v <= 4
    ensures v <= 8
{
    let z: u32 = v as u32;
    assert z <= 4;
}
#spec run
use model::same;
spec fn first_word(s: Seq<u64>) -> u64 {
    if s.len() > 0 { s[0] } else { 0 }
}
pub fn first(values: &[u64]) -> u64
    requires values.len() > 0
    ensures result == first_word(values@);
example first([17, 256]) == 17;
example first([9]) != 17;
pub fn replace(data: &mut [u8])
    requires data.len() >= 3
    ensures same(old(data)@, data@);
MKT
run
reject 's/#spec model/#spec missing/'
reject 's/pub spec fn same/spec fn same/'
reject 's/pub lemma bound/lemma bound/'
reject 's/model::bound/run::bound/'
reject 's/let z: u32/let z: u64/'
reject 's/assert i < 3;/assert hidden < 3;/'
reject 's/ghost let image = data@;/ghost let image = data@; let exposed: u8 = image[0];/'
reject 's/ghost let image = data@;/ghost let image = data@; let leaked: \&[u8] = \&image;/'
reject 's/same(old(data)@, data@)/same(old(data)@@, data@)/'
trap101 's/assert i < 3;/assert i < 1;/'
trap101 's/assert z <= 4;/assert z < 4;/'
trap101 's/left\[0\] == right\[0\]/left[1] == right[1]/'
reject 's/first_word(values@)/first_word(values@@)/'
reject 's/Seq<u64>/Seq<u32>/'
reject 's/first_word(values@)/first_word(17@)/'
reject 's/ghost let original = bytes@;/ghost let original = bytes@; let leaked: u8 = original[1];/'
reject 's/assert original\[1\] == 2;/assert unknown[1] == 2;/'
trap101 's/assert original\[1\] == 2;/assert original[1] == 7;/'
build "$checked" "$work/main.mkt"
[ "$(grep -c '^m_bool admitted=1;' "$work/test.c")" = 2 ]
cc -std=c11 -Werror=return-type -DMAKOTO_TEST "$work/test.c" -o "$work/examples"
"$work/examples"
echo 'Static allocation checks, Result propagation, qualified lemmas and ghost snapshots passed 37 refusals and seven runtime traps.'
