# An array of 4097 bytes that is written out, which Lean reads in two halves
# of unequal length.
. "$here/lib-state.sh"
with_lean
step_package source
text=ab
while [ ${#text} -lt 4096 ]; do text=$text$text; done
for name in exact preview; do
    declared source $name 's:&mut [u8;4097]' "[0u8;4097] => b\"${text}c\""
    defined source $name 's:&mut [u8;4097]' " s = b\"${text}c\"; 0 "
done
learn source --compare all lean-full-state ../proof
proved
