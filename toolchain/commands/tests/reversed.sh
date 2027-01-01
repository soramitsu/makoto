# The conservation law of examples/ledger, and the same law reversed. Exactly
# the goals about that law may reopen: one for each return and both examples.
. "$tests/lib.sh"
# One producer. More of them report in the order in which they finish.
export KAMOTSU_JOBS=1
from=$(CDPATH='' cd "$tests/../../../examples/ledger" && pwd -P)
mkdir ledger ledger/src
cp "$from/Kamotsu.toml" ledger/
cp "$from"/src/*.mkt ledger/src/
cd ledger
json prove
run prove
note 'The law reversed'
rm -f Kamotsu.lock
[ "$(grep -c 'ensures sum(ledger) == sum(old(ledger));' src/ledger.spec.mkt)" -eq 1 ]
edit src/ledger.spec.mkt 'sum(ledger) == sum(old(ledger))' 'sum(ledger) != sum(old(ledger))'
json prove
run prove
show Kamotsu.lock
