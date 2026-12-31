# The programs of the examples, released, verified and built again from the
# lock with Lean hidden. proof-*.sh of the same names look at their goals.
. "$here/lib-proof.sh"
for name in search divrem mask codec fill ledger; do example_program $name; done
