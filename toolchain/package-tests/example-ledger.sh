# examples/ledger: a transfer between two entries, and one that credits a
# unit too many.
. "$here/lib.sh"
. "$here/lib-example.sh"
with_lean
through ledger
note 'A credit of one unit too many'
example ledger credit
once credit/src/ledger.mkt '    ledger[to] += amount;
' '    ledger[to] += amount + 1;
'
refuse credit ledger 'ledger::transfer#s24.postcondition.2'
