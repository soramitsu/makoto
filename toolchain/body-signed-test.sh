#!/bin/sh
# The 12 original statements were exported by S0 after independently
# checking these signed examples. Check the spelling of both endpoints.
set -eu
derive=${1:?expected makoto-derive}
driver=${2:?expected makoto-package}
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-status.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pkg=$work/pkg
mkdir -p "$pkg/src"
cat > "$pkg/Kamotsu.toml" <<'MANIFEST'
[package]
name = "seed_derive"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[capabilities]
io = true
alloc = true
env = true
fs = true
MANIFEST
printf 'mod status;\nfn main() {}\n' > "$pkg/src/main.mkt"
echo 'pub fn zero(x: i64) -> bool { return x == 0; }' > "$pkg/src/status.mkt"
cat > "$work/original" <<'SRC'
pub fn zero(x: i64) -> bool
    ensures result ==> x == 0
    ensures !result ==> x != 0;

example zero(0) admits true;
example zero(1) forbids true;
example zero(9223372036854775807) admits false;
example zero(-1) admits false;
example zero(-9223372036854775808) admits false;
SRC
spec=$pkg/src/status.spec.mkt
cp "$work/original" "$spec"
"$driver" source "$pkg" > "$work/input"
"$derive" inventory-full "$work/input" > "$work/archive"
if command -v sha256sum >/dev/null 2>&1; then
    hash=$(sha256sum < "$work/archive")
else
    hash=$(shasum -a 256 < "$work/archive")
fi
[ "${hash%% *}" = bc8dac740a491ba808c02f2f5ea39cd7244074494b4538397dbc7d04a178ba2a ]
refuse() {
    sed "$1" "$work/original" > "$spec"
    "$driver" source "$pkg" > "$work/input"
    status=0
    "$derive" inventory-full "$work/input" > "$work/out" 2> "$work/err" || status=$?
    [ "$status" = 1 ] && [ ! -s "$work/out" ] || exit 1
    grep -Fq "$2" "$work/err"
}
refuse 's/zero(0) admits true/zero(0) admits false/' 'Cannot establish status::@example1#d.example.2'
refuse 's/zero(-1) admits false/zero(-1) admits true/' 'Cannot establish status::@example4#d.example.2'
refuse 's/9223372036854775807/9223372036854775808/' 'Cannot generate statement inventory.'
refuse 's/-9223372036854775808/-9223372036854775809/' 'Cannot generate statement inventory.'
echo 'Matched 12 signed statements and rejected two false examples and two out-of-range values.'
