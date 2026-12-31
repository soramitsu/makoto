# The review of a program names the interfaces of its linked libraries, and a
# library can be reviewed in its own checkout, where a weaker contract is
# another subject.
. "$here/lib-review.sh"
copy "$root/examples/0.2/kvstore" kvstore
review kvstore
for module in kvstore collections string; do must grep -q "{\"digest\":\"sha256:[0-9a-f]*\",\"module\":\"$module\"}" "$log/$step.out"; done
json --package kvstore review --expect-review "$pin"
brief
copy "$root/std/text" text
review text
original=$pin
once text/src/string.spec.mkt 'ensures result == bytes(self).len()' 'ensures result <= bytes(self).len()'
json --package text review --expect-review "$original"
brief
review text
must test "$pin" != "$original"
