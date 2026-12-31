# The review of a package with traits covers the contracts of the
# implementations and the logical functions that they use: a derived Clone, an
# inherited comparison of u64, one that Key states again, and generic users
# of both.
. "$here/lib-review.sh"
copy "$root/examples/0.2/sorted" sorted
code=sorted/src/key.mkt
review sorted
original=$pin
must grep -q '"trait_implementations":"sha256:' "$log/$step.out"
json --package sorted review --expect-review "$pin"
brief
note 'Other code, and a logical function that nothing uses'
once $code 'if self.major < other.major' 'let a = self.major; if a < other.major'
{ echo 'spec fn minor(a: u32, b: u32) -> bool { a <= b }'; cat $code; } > changed
cp changed $code
review sorted
must test "$pin" = "$original"
note 'The contract uses it, and then it changes'
once $code 'a.minor <= b.minor' 'minor(a.minor, b.minor)'
review sorted
helper=$pin
must test "$helper" != "$original"
once $code '{ a <= b }' '{ a >= b }'
review sorted
must test "$pin" != "$helper"
json --package sorted review --expect-review "$helper"
brief
note 'A clause at the implementation that is not the declared contract'
once $code '== (self == other)' '== (self != other)'
json --package sorted review
brief
