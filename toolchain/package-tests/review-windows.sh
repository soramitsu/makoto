# The programs of the machine code audit for Windows: their contracts can be
# reviewed, a change of them is another subject, and a program without a
# contract has nothing to review. Then a recursion that forgets a byte, which
# the program itself would not show.
. "$here/lib-review.sh"
for name in octet workspace pair; do
    note $name
    copy "$root/formal/native/windows/fixtures/$name" $name
    review $name
    printf '\n// Changed review subject\n' >> $name/src/main.spec.mkt
    json --package $name review --expect-review "$pin"
    brief
    rm $name/src/main.spec.mkt
    echo 'fn main() {}' > $name/src/main.mkt
    json --package $name review --write payload.json
    brief
    must test ! -e payload.json
    must test ! -e $name/payload.json
done
note 'The recursion'
copy "$root/formal/native/windows/fixtures/workspace" recursion
review recursion
json --package recursion check --expect-review "$pin"
brief
once recursion/src/main.mkt 'accumulate(prior, subtotal)' 'accumulate(0, subtotal)'
json --package recursion check --expect-review "$pin"
brief
