#!/bin/sh
# Exercise both arms, the error sign, and propagation across a change in
# success type. Compile-time refusals include errors in an untaken arm.
set -eu
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-result.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/original" <<'MKT'
#[derive(Copy)]
enum Failure { Empty, TooLarge }

fn convert(n: usize) -> Result<usize, Failure>
    ensures match result {
        Ok(v) => v == n && v > 0 && v <= 255,
        Err(e) => (e == Failure::Empty && n == 0) || (e == Failure::TooLarge && n > 255),
    }
{
    if n == 0 { return Err(Failure::Empty); }
    if n > 255 { return Err(Failure::TooLarge); }
    return Ok(n);
}
fn narrow(n: usize) -> Result<u8, Failure> {
    let v = convert(n)?;
    return Ok(v as u8);
}
fn signed(v: bool) -> Result<(), i64>
    ensures match result { Err(code) => code == -45i64, Ok(_) => v }
{
    if v { return Ok(()); }
    Err(-45i64)
}
fn classify(n: usize) -> usize {
    let a = narrow(n);
    match a {
        Ok(x) => { return x as usize; }
        Err(e) => {
            if e == Failure::TooLarge { return 999; }
            return 0;
        }
    }
}
fn wide(x: u128) -> Result<u128, u8> {
    return Ok(x);
}
fn main() {
    let err = narrow(0);
    let full = wide(u128::MAX);
    let ordinary = classify(54);
    let empty = classify(0);
    let oversized = classify(257);
    assert oversized == 999;
    assert empty == 0;
    assert ordinary == 54;
    assert full == Ok(u128::MAX);
    assert err == Err(Failure::Empty);
    assert err != Err(Failure::TooLarge);
    let fail: Result<(), i64> = signed(false);
    match fail {
        Err(code) => { assert code == -45i64; }
        Ok(_) => { assert false; }
    }
    match signed(true) {
        Ok(_) => { assert true; }
        Err(_) => { assert false; }
    }
}
MKT
run() {
    "$compiler" < "$work/input" > "$work/program.c"
    cc -std=c11 -O1 -Werror=return-type "$work/program.c" -o "$work/program"
    status=0
    "$work/program" > "$work/out" 2>&1 || status=$?
    if [ "$status" != "$1" ]; then echo "Unexpected status $status for $2" >&2;exit 1;fi
}
change() {
    sed "$1" "$work/original" > "$work/input"
    if cmp -s "$work/original" "$work/input"; then echo "No change for $1" >&2;exit 1;fi
}
refuse() {
    change "$1"
    status=0
    "$compiler" < "$work/input" > "$work/program.c" 2> "$work/log" || status=$?
    if [ "$status" != 1 ]; then echo "Expected rejection for $1" >&2;exit 1;fi
}
for compiler do
    cp "$work/original" "$work/input"
    run 0 original
    change 's/return Ok(n);/return Ok((n + 0),);/;s/Err(-45i64)/Err(-45i64,)/;s/return Ok(());/return Ok((),);/'
    run 0 trailing-comma
    refuse 's/return Ok(n);/return Ok(n, n);/'
    refuse 's/return Ok(n);/return Ok(n,,);/'
    refuse 's/return Ok(n);/return Ok(,);/'
    refuse 's/Err(-45i64)/Err(-45i64, 0)/'
    for mutation in 's/return Ok(n);/return Ok(n + 1);/' \
        's/return Err(Failure::Empty);/return Err(Failure::TooLarge);/' \
        's/code == -45i64, Ok/code == -46i64, Ok/' \
        's/Ok(_) => v/Ok(_) => !v/' \
        's/err != Err(Failure::TooLarge)/err == Err(Failure::TooLarge)/'; do
        change "$mutation"
        run 101 "$mutation"
    done
    refuse 's/Ok(_) => { assert false; }/Err(_) => { assert false; }/'
    refuse 's/Err(_) => { assert false; }/Ok(_) => { assert false; }/'
    refuse '/Err(_) => { assert false; }/d'
    refuse 's/Err(_) =>/None =>/'
    refuse 's/Ok(x) =>/Some(x) =>/'
    refuse 's/Ok(_) => { assert false; }/Ok(()) => { assert false; }/'
    refuse 's/Ok(_) => { assert false; }/Ok(x) => { assert false; }/'
    refuse 's/return x as usize/return e as usize/'
    refuse 's/return Ok(n);/return Ok(false);/'
    refuse 's/return Ok(());/return Ok(1);/'
    refuse 's/return Err(Failure::Empty);/return Err(0usize);/'
    refuse 's/return Ok(v as u8);/return Ok(v);/'
    refuse 's/Result<u8, Failure>/Result<u8, u8>/'
    refuse 's/Result<(), i64> =/Result<(), i32> =/'
    refuse 's/Result<usize, Failure>/Result<usize, Missing>/'
    refuse 's/Result<(), i64> =/Result<(), i64, u8> =/'
    refuse 's/Result<(), i64> =/Result<(),> =/'
    refuse 's/Ok(v) => v/Err(v) => v/'
    refuse 's/Ok(_) => v/Ok(_) => code == 0/'
    refuse 's/err != Err(Failure::TooLarge)/err != Ok(false)/'
    refuse 's/let v = convert(n)?;/let v: u8 = convert(n)?;/'
    refuse 's/let v = convert(n)?;/let v: usize = convert(n);/'
done
echo 'Result propagation, signed errors, five runtime faults and 26 refusals passed.'
