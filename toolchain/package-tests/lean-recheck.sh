# The kernel changes during an approved check and during approved releases:
# nothing is written then, and the same release is published with the kernel
# that was approved.
. "$here/lib-recheck.sh"
# What a package holds outside the work area of the tool: the mode, inode,
# time and bytes of each file, each link and the mode of each directory.
state() { # PACKAGE FILE
    find "$1" -path "$1/target/kamotsu" -prune -o -type f -print | LC_ALL=C sort > list
    {
        tr '\n' '\0' < list | xargs -0 ls -li
        tr '\n' '\0' < list | xargs -0 openssl dgst -sha256
        find "$1" -path "$1/target/kamotsu" -prune -o -type l -exec ls -l {} \; | LC_ALL=C sort
        find "$1" -path "$1/target/kamotsu" -prune -o -type d -exec ls -ld {} \; | awk '{ print $1, $NF }' | LC_ALL=C sort
    } > "$2"
    : > stamp
}
unchanged() { # PACKAGE FILE
    must test -z "$(find "$1" -path "$1/target/kamotsu" -prune -o -type f -newer stamp -print)"
    state "$1" now
    must cmp now "$2"
    note 'the package is as it was'
}
keeps_nothing() { must test -z "$(bases "$1")"; issued_none; note 'no base is kept, and no receipt'; }

note 'check'
new_package app
approve app check
held held
early app check --expect-plan "$approved"
must test -z "$(bases app)"
watch later app check --expect-plan "$approved"
late "$none_held"
silent '"kind":"check"'
says 'using the Lean profile'
keeps_nothing app
rm "$added"

note 'the first release'
new_package word library
mkdir word/target
approve word 'build --release' --release
first=$approved
state word before
held held
early word build --release --unreviewed --expect-plan "$first"
must test -z "$(bases word)"
watch later word build --release --unreviewed --expect-plan "$first"
late "$none_held"
silent '"kind":"release"'
unchanged word before
for path in Kamotsu.lock target/release target/releases; do must test ! -e "word/$path"; done
keeps_nothing word
rm "$added"

note 'the same release with the approved kernel'
held held
watch keep_it word build --release --unreviewed --expect-plan "$first"
passes
must test -f word/Kamotsu.lock
must test -f word/target/release/word.ofuda
keeps_nothing word

note 'a later release of changed sources'
printf '%s\n' "$count" | sed 's/else { 0 }/else { 0 + 0 }/' > word/src/word.mkt
approve word 'build --release' --release
must test "$approved" != "$first"
state word before
must grep -q 'word/target/release -> ' before
held held
early word build --release --unreviewed --expect-plan "$approved"
watch later word build --release --unreviewed --expect-plan "$approved"
late "$none_held"
silent '"kind":"release"'
unchanged word before
keeps_nothing word
rm "$added"
