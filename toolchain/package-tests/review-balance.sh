# What a user of `transfer` relies on, as a test that neither the contract nor
# the review digest knows: the whole balance can be sent, and nothing at all.
. "$here/lib-review.sh"
copy "$root/examples/transfer" transfer
cat >> transfer/src/main.mkt << 'END'

#[test]
fn exact_balance() {
    let mut a: u64 = 3;
    let mut b: u64 = 5;
    let ok = transfer(&mut a, &mut b, 3);
    assert ok && a == 0 && b == 8;
    let zero = transfer(&mut a, &mut b, 0);
    assert zero && a == 0 && b == 8;
}
END
json --package transfer test
brief
once transfer/src/bank.mkt 'from < amount' 'from <= amount'
once transfer/src/bank.spec.mkt 'old(from) >= amount' 'old(from) > amount'
json --package transfer test
brief
