# A release with contracts by cases, see proof-contracts.sh. The verifier says
# how many equations it checked.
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
coverage finite
id=$(awk '$5 == "makoto-linear/4-finite-contracts/1" { print $1; exit }' rows)
json --package finite check
brief
native_release finite finite
json --package finite verify --unreviewed "$certificate" "$artifact"
grep -c '4 equations on 2 functions' "$log/$step.out" | record 'lines that name 4 equations on 2 functions'
brief
with_evidence 'without weights' "$id" 'set .weights []'
with_evidence 'of the general profile' "$id" 'set .profile "makoto-linear/4"'
once $source 'u8 { 7 }' 'u8 { 6 }'
verify_release
json --package finite build --release --unreviewed
brief
