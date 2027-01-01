# A weaker contract of one key type in examples/0.2/sorted: the goals of the
# u64 instances are the same as before, and the promise about equality is the
# goal that opens.
. "$here/lib-package.sh"
cmp='key::<key::Key as cmp::Ord>::cmp'
statements() { # FILE
    kamotsu=$tool tool=$makotoc
    json obligations sorted
    tool=$kamotsu
    # The identity of each goal, in the order of the names.
    sed -n 's/.*"goal":"\([^"]*\)","id":"\([^"]*\)","kind":"obligation".*/\2 \1/p' "$log/$step.out" | sort > "$1"
    must test -s "$1"
    echo "$(wc -l < "$1" | tr -d ' ') goals, $(sha < "$1")" > "$log/$step.out"
}
example sorted
statements before
item sorted "$cmp"
changing=src/key.mkt
change '        ensures (result == Ordering::Equal) == (self == other)
' '        ensures (result == Ordering::Equal) ==> (self == other)
'
statements after
item sorted "$cmp"
open_goals sorted
sed 's/ .*//' before > names
sed 's/ .*//' after | must cmp - names
for method in insertion_sort binary_search count sorted_le; do
    for type in u64 key::Key; do must grep -q "^sorted::$method<$type>#" names; done
done
grep '<u64>' before > integers
grep '<u64>' after | must cmp - integers
note "$(wc -l < integers | tr -d ' ') goals of u64 instances are the same"
diff before after | sed -n 's/^> \(.*\) sha256:.*/\1/p' | record 'the goals that are not the same'
must test "$(diff before after | grep -c "^> $cmp#d.impl_contract\\.")" = 2
