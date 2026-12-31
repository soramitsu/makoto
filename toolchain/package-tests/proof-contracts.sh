# Contracts by cases: `contract_cases` lists results for inputs, which are
# checked by running the function, and a caller can use the equation of its
# input and no other. Cases that are wrong, out of range, spelled in another
# way or listed twice are refused by number.
. "$here/lib-proof.sh"
one_module finite finite makoto-linear/4 << 'END'

#[contract_cases("(2) => (7)", "(3) => (7)")]
fn sample(x: u8) -> u8 { 7 }
#[contract_cases("(0) => ((),1)", "(1) => ((),2)")]
fn advance(x: &mut u8) { if x < 2 { x = x + 1; } }
#[test]
fn check_sample() {
    let x = sample(2);
    assert x == 7;
    if x != 7 { assert false; }
    let mut y: u8 = 0;
    let mut i: u8 = 0;
    while i < 2
        invariant i <= 2
        decreases 2 - i
    {
        advance(&mut y);
        assert y == 1 || y == 2;
        i = i + 1;
    }
}
END
source=finite/src/window.mkt
cp $source original
coverage finite
cp rows first
kind=makoto-linear/4-finite-contracts/1
must test "$(awk -v kind=$kind '$5 == kind && $2 == "assert" && $8 == "-"' rows | wc -l)" -eq 3
must test "$(awk -v kind=$kind '$5 == kind' rows | wc -l)" -eq 3
id=$(awk -v kind=$kind '$5 == kind { print $1; exit }' rows)
digest_in() { ID=$id awk '$1 == ENVIRON["ID"] { print $6 }' "$1"; }
edited() { # TEXT NEW_TEXT
    note "$1 becomes ${2:-nothing}"
    cp original $source
    once $source "$1" "$2"
    coverage finite
}
edited '{ 7 }' '{ if x == 4 { return 0; } 7 }'
must test "$(digest_in rows)" = "$(digest_in first)"
note 'the goal is the same'
open() { edited "$@"; must test -n "$(open_rows)"; }
open 'assert x == 7' 'assert x == 6'
open 'y == 1 || y == 2' 'y == 2'
open 'y == 1 || y == 2' 'y == 1'
open 'if x != 7' 'if x == 7'
open '"(2) => (7)", ' ''
open ', "(1) => ((),2)"' ''
open '-> u8 { 7 }' '-> u8 requires x != 2 { 7 }'
for given in '(3) => (8)' '(2) => (7)' '(256) => (7)' '(-1) => (7)' '(03) => (7)' '(3) => (7,0)'; do edited '(3) => (7)' "$given"; done

note 'Arrays'
array='#[contract_cases("([1;2]) => (1)")]
fn read(data: [u8; 2]) -> u8 { data[0] }
#[test] fn reads() { let x = read([1, 1]); assert x == 1; }'
echo "$array" > original
cp original $source
coverage finite
must test -z "$(open_rows)"
for input in '[1,1]' '[1;0]' '[1;1]' '[1;3]' '[1;999999999999999999999]' '[1;65536]'; do edited '[1;2]' "$input"; done
