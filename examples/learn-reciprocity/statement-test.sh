#!/bin/sh
# Test type extraction independently of the kernel and of proof generation.
# This tiny graph exercises syntax only. It is never accepted as a proof.
set -eu
cd "$1"
cat > small <<'DATA'
{"in":1,"str":{"pre":0,"str":"Test"}}
{"in":2,"str":{"pre":1,"str":"id"}}
{"in":3,"str":{"pre":0,"str":"u"}}
{"il":1,"param":3}
{"il":2,"succ":1}
{"ie":0,"sort":2}
{"bvar":0,"ie":1}
{"bvar":1,"ie":2}
{"forallE":{"binderInfo":"default","body":2,"name":0,"type":1},"ie":3}
{"forallE":{"binderInfo":"default","body":3,"name":0,"type":0},"ie":4}
{"thm":{"all":[2],"levelParams":[3],"name":2,"type":4,"value":1}}
DATA
./statement small > actual
diff -u - actual <<'TYPE'
theorem Test.id.{u}
(forall Sort(succ(u))
(forall #0
#1))
TYPE
reject() {
    status=0
    ./statement bad > out 2> err || status=$?
    test "$status" = 1 && test ! -s out && grep -q 'Cannot reconstruct' err || exit 1
}
: > bad
reject
printf '%s' '{"ie":0,"sort":0}' > bad
reject
for edit in '1d' '4d' '7d' '9s/"body":2/"body":3/' '11s/"name":2/"name":1/' '11s/"type":4/"type":9/'; do
    sed "$edit" small > bad
    reject
done
# The same theorem name with a different bound variable is a different type.
sed '9s/"body":2/"body":1/' small > changed
./statement changed > other
if cmp -s actual other; then exit 1; fi
# Traversing an unrelated long record across two blocks preserves the type.
head -n 6 small > split
printf '%s' '{"ie":80,"strVal":"' >> split
dd if=/dev/zero bs=65536 count=1 2>/dev/null | tr '\000' x >> split
printf '%s\n' '"}' >> split
tail -n 5 small >> split
./statement split > other
cmp actual other
echo 'Reconstructed binders and levels, refused 8 malformed type graphs'
