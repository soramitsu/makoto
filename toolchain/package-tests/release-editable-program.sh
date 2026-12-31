# A program with a pinned dependency is released and verified in place too.
. "$here/lib-editable.sh"
root_=first/app
rm $root_/src/app.mkt $root_/src/app.spec.mkt
echo 'fn main() {}' > $root_/src/main.mkt
manifest app "$from_local" program > $root_/Kamotsu.toml
release $root_ app
grep '"kind":"release"' said > record
flat "$certificate" > parts
grep -E '^\.(ofuda|package\.kind) ' parts | record 'the certificate'
must grep -qxF '.ofuda 3' parts
must grep -qxF '.package.kind "bin"' parts
must grep -qxF ".sources.lock \"$(lock_of $root_)\"" parts
must test ! -e "$out/app.sources"
accepted $root_
release $root_ app --locked
grep '"kind":"release"' said | must cmp - record
note 'the locked release is the same'
