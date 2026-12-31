# examples/transfer with the native checker, although its lock is of Lean:
# coverage changes neither the lock nor what is published, and `prove`
# replaces the lock only when it proves everything. Then a credit without its
# guard, whose overflow stays open.
. "$here/lib-proof.sh"
copy "$root/examples/transfer" transfer
cp transfer/Kamotsu.lock lock
json --package transfer proof-coverage --report "$work/coverage.json"
grep '"kind":"proof-coverage"' "$log/$step.out" > said
brief
flat said | grep '^\.obligations' > said.goals
flat coverage.json > report
grep '^\.obligations' report | must cmp - said.goals
echo 'the report has the same goals' > "$log/$step.out"
grep -E '^\.(profile|total|replayed|open|definition_admission_error) ' report | record 'the counts of the report'
must test "$(grep -c '^\.obligations\[[0-9]*\]\.translation "' report)" = 28
json --package transfer check
brief
must cmp transfer/Kamotsu.lock lock
unpublished transfer
coverage transfer
json --package transfer prove --native-proofs
brief every
cp transfer/Kamotsu.lock native
note 'Lean, which is not installed, and both at once'
json --package transfer prove --lean-proofs
brief
must cmp transfer/Kamotsu.lock native
run --package transfer build --release --unreviewed --lean-proofs --native-proofs

note 'Without the guard of the credit'
copy "$root/examples/transfer" unguarded
once unguarded/src/bank.mkt '    if to > u64::MAX - amount {
        return false;
    }
' ''
coverage unguarded
stays_open unguarded
must cmp unguarded/Kamotsu.lock lock
