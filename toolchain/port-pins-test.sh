#!/bin/sh
# Both the selected revision and the on-disk patch bytes must match.
set -eu
pkg=$1
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-ports.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
one=0123456789abcdef0123456789abcdef01234567
other=0123456789abcdef0123456789abcdef01234568
hash=ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad
for name in a ab; do
    revision=$one
    if [ "$name" = ab ]; then revision=$other; fi
    cat >> "$tmp/sources" <<TOML
[libraries.$name]
url = "https://github.com/soramitsu/makoto-$name.git"
revision = "$revision"
sha256 = "$hash"
TOML
    cat >> "$tmp/template" <<TOML
[$name]
revision = "$revision"
patch_sha256 = "$hash"
TOML
    printf abc > "$tmp/$name-01234567-port.patch"
    printf '%s %s %s\n' "$name" "$revision" "$hash" >> "$tmp/expected"
done
cp "$tmp/template" "$tmp/ports.toml"
"$pkg" port-pins "$tmp/sources" "$tmp" > "$tmp/out"
cmp "$tmp/expected" "$tmp/out"
count=0
reject() {
    sed "$1" "$tmp/template" > "$tmp/ports.toml"
    code=0
    "$pkg" port-pins "$tmp/sources" "$tmp" > "$tmp/out" 2> "$tmp/log" || code=$?
    if [ "$code" -ne 1 ] || [ -s "$tmp/out" ] || [ ! -s "$tmp/log" ]; then
        echo "Bad development patch accepted ($1)" >&2
        exit 1
    fi
    count=$((count+1))
}
reject 's/\[ab\]/[a]/'
reject 's|\[ab\]|[../ab]|'
reject 's/\[ab\]/[abc]/'
reject 's/\[ab\]/[libraries.ab]/'
reject "s/$other/$one/"
reject "s/$one/$other/"
reject 's/revision = "0/revision = "g/'
reject 's/patch_sha256/sha256/'
reject 's/ba78/a78/'
reject 's/ba78/ba79/'
reject 's/ba78/BA78/'
reject '/^revision/d'
reject "\$d"
reject '1,6d'
printf d >> "$tmp/ab-01234567-port.patch"
reject ''
rm "$tmp/ab-01234567-port.patch"
reject ''
echo "Development port checks passed two patches and $count refusals."
