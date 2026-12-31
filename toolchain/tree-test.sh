#!/bin/sh
# An independently computed export pin covers paths as raw bytes, Git
# modes, a binary payload, a trailing newline in a name and an empty file.
set -eu
package=$1
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-tree.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C
pin=c351d0f25acde26d82e10535663a03a4ed4af5be9e785def8db98cd579598006
empty=e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855
root=$tmp/alpha
list=$tmp/pins
mkdir -p "$root/a" "$tmp/beta"
printf 'run\n' > "$root/a/x"
chmod 700 "$root/a/x"
: > "$root/a0"
printf 'hello' > "$root/b name
"
printf '\000\377' > "$root/a-other"
[ "$("$package" tree "$root")" = "$pin" ]
[ "$("$package" verify-tree "$root" "$pin")" = "$pin" ]
[ "$("$package" tree "$tmp/beta")" = "$empty" ]
entry() {
    printf '[libraries.%s]\nurl = "https://github.com/soramitsu/makoto-%s.git"\n' "$1" "$1"
    printf 'revision = "0000000000000000000000000000000000000000"\nsha256 = "%s"\n' "$2"
}
{
    echo '# Local test catalog'
    entry alpha "$pin"
    echo
    entry beta "$empty"
} > "$list"
[ "$("$package" verify-catalog "$tmp" "$list")" = '2 exported library trees verified.' ]

refuse() {
    rc=0
    "$package" "$@" > "$tmp/out" 2> "$tmp/err" || rc=$?
    if [ "$rc" -ne 1 ] || [ -s "$tmp/out" ]; then
        echo "unexpected result for $* ($rc)" >&2
        exit 1
    fi
}
refuse verify-tree "$root" "$empty"
refuse verify-tree "$root" "$pin "
refuse tree "$root/a/x"
refuse tree "$tmp/missing"
chmod 600 "$root/a/x"
refuse verify-tree "$root" "$pin"
chmod 700 "$root/a/x"
printf '!!' > "$root/a-other"
refuse verify-catalog "$tmp" "$list"
printf '\000\377' > "$root/a-other"
mv "$root/a0" "$root/a1"
refuse verify-tree "$root" "$pin"
mv "$root/a1" "$root/a0"
ln -s a "$root/link"
refuse tree "$root"
rm "$root/link"
ln -s a0 "$root/link"
refuse verify-tree "$root" "$pin"
rm "$root/link"
mkdir "$root/.git"
refuse tree "$root"
rmdir "$root/.git"
mkfifo "$root/pipe"
refuse tree "$root"
rm "$root/pipe"
[ "$("$package" tree "$root")" = "$pin" ]

for edit in 's/alpha]/..]/' 's/beta]/alpha]/' 's/00000/ggggg/' 's/https/http/' \
    's/sha256/sha1/' "\$d" 's/alpha]/ALPHA]/' 's/soramitsu/soramitsu1/'; do
    sed "$edit" "$list" > "$tmp/bad"
    refuse verify-catalog "$tmp" "$tmp/bad"
done
{ entry beta "$empty"; entry alpha "$pin"; } > "$tmp/bad"
refuse verify-catalog "$tmp" "$tmp/bad"
: > "$tmp/bad"
refuse verify-catalog "$tmp" "$tmp/bad"
echo 'Library tree order, modes, file digests and 21 refusals passed.'

