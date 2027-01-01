# `prove --item` without a lock writes the complete lock, with the goals that
# it did not try as not yet proved. With a lock it changes only the entries of
# the item.
. "$here/lib-proof.sh"
copy "$fixtures/soundness/lie_justifies_unreachable" lie
must test ! -e lie/Kamotsu.lock
package_goals lie > goals
must test "$(sed 's/ .*//' goals | tr '\n' ' ')" = 'main::lie#s0.postcondition.1 main::use_lie#s1.unreachable.1 '
json --package lie prove --item main::use_lie
must test "$status" = 0
must test "$(grep -c '"kind":"obligation"' "$log/$step.out")" = 1
must grep -q '"id":"main::use_lie#s1.unreachable.1","kind":"obligation"' "$log/$step.out"
sed -n 's/.*"message":"\(there was no Kamotsu.lock: [^"]*\)".*/\1/p' "$log/$step.out" > said
brief
record 'what the command says' < said
entries lie > first
sed 's/ [^ ]*$//' first | must cmp - goals
record 'the lock' < first

# The other goal is false.
json --package lie prove --item main::lie
must test "$status" = 1
brief
entries lie | must cmp - first
note 'the entries are the same'
