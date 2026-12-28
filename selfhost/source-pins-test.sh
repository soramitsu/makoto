#!/bin/sh
# Reject a malformed suffix without exposing a partial checkout plan.
set -eu
pkg=$1
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-pins.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
one=0123456789abcdef0123456789abcdef01234567
tree=0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef
cat > "$tmp/input" <<TOML
# Unpatched sources
[libraries.a]
url = "https://github.com/soramitsu/makoto-a.git"
revision = "$one"
sha256 = "$tree"

[release.a]
patch = "a-01234567-proofs.patch"
patch_sha256 = "$tree"
sha256 = "$tree"

[libraries.b]
url = "https://github.com/soramitsu/makoto-b.git"
revision = "$one"
sha256 = "$tree"
TOML
printf '%s %s %s\n' a "$one" "$tree" b "$one" "$tree" > "$tmp/expected"
"$pkg" source-pins "$tmp/input" > "$tmp/out"
cmp "$tmp/expected" "$tmp/out"
count=0
reject() {
    sed "$1" "$tmp/input" > "$tmp/bad"
    if "$pkg" source-pins "$tmp/bad" > "$tmp/out" 2> "$tmp/log"; then
        echo "Accepted invalid source list ($1)" >&2
        exit 1
    fi
    [ ! -s "$tmp/out" ]
    count=$((count+1))
}
reject 's/libraries.b/libraries.a/'
reject 's/libraries.a/libraries.z/'
reject 's,libraries.b,libraries.../b,'
reject 's/libraries.b/libraries.-b/'
reject 's/github.com/example.com/'
reject 's|makoto-b.git|../b.git|'
reject 's/revision = "0/revision = "Z/'
reject '/^revision/d'
reject "\$d"
reject "\$s/01/1/"
reject "\$s/a/A/"
reject 's|a-01234567|../a-01234567|'
reject 's/^patch_sha256/sha256/'
reject 's/^patch_sha256 = "0/patch_sha256 = "g/'
reject 's/release.a/unknown.a/'
reject 's/release.a/linked_services/'
reject 's/libraries.b/services.b/'
echo "Source pin projection passed two entries and $count refusals."
