# Two proof scripts of examples/transfer under the Lean profile: one for an
# earlier goal, which still works, and one that needs a decision procedure in
# native code, which is refused. toolchain/commands/tests/scripts.sh has the
# other cases of scripts.
. "$here/lib.sh"
. "$here/lib-example.sh"
with_lean
example transfer
cd transfer
goal() { ID="id = \"$1\"" awk '$0 == ENVIRON["ID"] { on = 1 } on && /^goal = / { gsub(/"/, "", $3); print $3; exit }' Kamotsu.lock; }
stale='bank::transfer#s3.overflow.1' native='bank::@example1#d.example.1'
file proofs/bank/transfer.proof "-- written for an earlier version of the goal

-- @goal $stale sha256:0101010101010101010101010101010101010101010101010101010101010101
ukehi_auto"
file proofs/bank/@example1.proof "-- @goal $native $(goal "$native")
native_decide"
expected=$(goal "$stale")
json prove
brief
must grep -q -x -F -e "-- @goal $stale $expected" proofs/bank/transfer.proof
note 'The header of the script has the present goal'
for id in "$stale" "$native" 'main::main#s8.overflow.1'; do
    ID="id = \"$id\"" awk '$0 == ENVIRON["ID"] { on = 1 } on && /^$/ { exit } on { print }' Kamotsu.lock | sed 's/^goal = .*/goal = (a digest)/' | record "the lock about $id"
done
note 'An obligation that is not there'
file proofs/bank/@example1.proof "-- @goal bank::@example1#d.example.9 $(goal "$native")
ukehi_auto"
json prove
brief
