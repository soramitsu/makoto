# Proof scripts under the Lean profile in a root that is edited in place: the
# proof of an earlier goal still works in both packages, and only the script of
# the root gets the digest of the current goal. The part needs the installation
# of Lean, see lean.sh.
# shellcheck disable=SC2046
. "$tests/lib.sh"
[ -d "$elan" ] || { echo "headers.sh: no Lean installation at $elan" >&2; exit 1; }
# An attempt may take long on a busy machine.
export ELAN_HOME=$elan KAMOTSU_JOBS=1 SANIWA_PRODUCER_SECONDS=900
profile=saniwa/0.1 bare=yes
publish leaf 1.0.0 leaf
index repos/index.toml leaf-1.0.0
package app app - local=../local
file app/src/main.mkt 'fn main() { let x = bank::half(8); assert 1 == 1; }'
package local local bank leaf@^1
file local/src/bank.mkt 'pub fn half(a: u8) -> u8 { a / 2 }'
file local/src/bank.spec.mkt 'pub fn half(a: u8) -> u8 ensures result == a / 2;'
cd app
json fetch $(reviewed ../repos/index.toml)
run prove
show Kamotsu.lock
old=sha256:0101010101010101010101010101010101010101010101010101010101010101
script() { # DIRECTORY FILE GOAL
    id=$(sed -n "s/^id = \"\($3\)\"/\1/p" Kamotsu.lock | tail -1)
    file "$1/proofs/$2.proof" "-- @goal $id $old
ukehi_auto"
}
script . main/main 'main::main#.*assert.*'
script ../local bank/half 'bank::half#.*postcondition.*'
mkdir -p proofs/bank
run prove
show proofs/main/main.proof
show ../local/proofs/bank/half.proof
tree ..
json prove
