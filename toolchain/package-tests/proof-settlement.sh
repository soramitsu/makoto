# examples/0.2/settlement: products of two u64 in u128. The largest total is
# proved from weights in the evidence, and one less is refused.
. "$here/lib-proof.sh"
copy "$root/examples/0.2/settlement" settlement
coverage settlement
native_release settlement settlement
program "$artifact"
id='main::max_total#s2.assert.1'
evidence_has "$id" '.prepared true'
without_weights "$id"
note 'One less'
copy "$root/examples/0.2/settlement" less
once less/src/main.mkt 'assert v == 340282366920938463426481119284349108225u128;' 'assert v == 340282366920938463426481119284349108224u128;'
stays_open less
