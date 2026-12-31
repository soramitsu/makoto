# examples/fill: a range of a slice is filled, and a loop that writes one
# element more.
. "$here/lib.sh"
. "$here/lib-example.sh"
with_lean
through fill
flat fill/target/release/fill.ofuda | grep -A 12 '^\.examples\[[0-9]*\]\.function "buffer::fill"$' | grep '\.\(exempt\|positive\|negative\)' | record 'the examples of buffer::fill'
note 'One element past the range'
example fill more
once more/src/buffer.mkt 'while i < hi
' 'while i <= hi
'
refuse more fill 'buffer::fill#s3.bounds.1'
