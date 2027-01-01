# examples/transfer: a payment between two balances, two releases that make
# the same evidence, and a debit before the failure return, which is refused
# and keeps the earlier release.
. "$here/lib.sh"
. "$here/lib-example.sh"
with_lean
through transfer
cd transfer
run explain "$(flat target/release/transfer.ofuda | sed -n 's/^\.obligations\[0\]\.id "\(.*\)"$/\1/p')"
run audit
cd ..

note 'Another copy, without a store of evidence'
example transfer another
json --package another build --release --unreviewed
brief
for name in transfer transfer.ofuda; do must cmp "another/target/release/$name" "transfer/target/release/$name"; done
must diff -r another/target/release/transfer.evidence transfer/target/release/transfer.evidence
note 'The program, the certificate and the evidence are the same'

note 'The debit before the failure return'
cp -R "$(released another)/." before
count=$(find another/target/releases/ -mindepth 1 -maxdepth 1 | wc -l)
once another/src/bank.mkt '    if to > u64::MAX - amount {
        return false;
    }
    from -= amount;
' '    from -= amount;
    if to > u64::MAX - amount {
        return false;
    }
'
json --package another build --release --unreviewed
brief
must diff -r "$(released another)" before
must test "$(find another/target/releases/ -mindepth 1 -maxdepth 1 | wc -l)" -eq "$count"
must test -z "$(ls another/target/kamotsu/staging 2> /dev/null)"
note 'The earlier release is still there, and no other'
