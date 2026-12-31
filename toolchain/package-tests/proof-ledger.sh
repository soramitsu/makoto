# examples/ledger: every goal is proved, its modules are released as a library,
# and a credit of one more is refused.
. "$here/lib-proof.sh"
example_library ledger ledger
example_defect ledger ledger '    ledger[to] += amount;
' '    ledger[to] += amount + 1;
'
