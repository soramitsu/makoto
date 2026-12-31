#!/bin/sh
# Source selections exercise an exact, named procedure on each regenerated
# proposition. They are separate from any historical release or witness.
set -eu
derive=${1:?expected makoto-derive}
driver=${2:?expected makoto-package}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-selections.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C
reject() {
    rc=0
    "$@" > "$work/out" 2> "$work/err" || rc=$?
    if [ "$rc" != 1 ] || [ -s "$work/out" ]; then
        echo "Expected refusal with no output from $*" >&2
        cat "$work/err" >&2
        exit 1
    fi
}

# One record-valued binder, one proof by projection. Supplying another
# valid procedure number must fail when that procedure cannot prove it.
pkg=$work/sample
mkdir -p "$pkg/src"
cat > "$pkg/Kamotsu.toml" <<'MANIFEST'
[package]
name = "sample"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.1.0"
[library]
modules = ["value"]
MANIFEST
cat > "$pkg/src/value.spec.mkt" <<'SPEC'
#[derive(Copy)]
pub struct Holder { pub value: usize, }
pub fn check(input: &Holder);
SPEC
echo 'pub fn check(input: &Holder) { assert input.value == input.value; }' > "$pkg/src/value.mkt"
pin=$work/sample.pin
wire=$work/sample.wire
cat > "$pin" <<'PIN'
makoto-source-archive/1 archive-coverage-v151 sha256:79a5bbe68524d54ac2d770cc2a64c80224df9878dd4e538fceeb30e213444a39 sha256:15171a795a3874111a3a582d10bf64c484d62b72b6b94bd220160f84aac5f063 1
PIN
"$derive" issue-selections-v1 "$pkg" "$pin" > "$wire"
cat > "$work/expected" <<'EXPECTED'
{"base":"sha256:74b316352e587e91322820af3d713da81ec3e9328f15c0e9b979102edc06bd78","goal":"sha256:c405b1bc3205cdc2d1ab51f3af77adac7167c592de9df58480a5f708c6a29028","id":"value::check#s0.assert.1","profile":"makoto-source-selection/1","method":2}
EXPECTED
cmp "$work/expected" "$wire"
"$derive" source-selections-v1 "$pkg" "$pin" "$wire"
reject "$derive" source-library-evidence-v1 "$pkg" "$pin" "$wire" --build
reject "$derive" issue-selections-v1 "$here/source-pinned/unicode_ident" "$here/source-pinned/unicode_ident.pin"
reject "$derive" issue-selections-v1 "$here/source-pinned/adler2" "$here/source-pinned/adler2.pin"
for edit in 's/":2}/":1}/' 's/":2}/":4}/' 's/":2}/":239}/' 's/":2}/":02}/' \
    's/":2}/":-2}/' 's/":2}/":2,"method":2}/' 's/":2}/":2,"weights":[[1]]}/' \
    's/sha256:7/sha256:8/' 's/sha256:c/sha256:d/' 's/check/check2/' \
    's|selection/1|selection/2|' 's|makoto-source-selection/1|makoto-linear/4|'; do
    sed "$edit" "$wire" > "$work/edited"
    if cmp -s "$wire" "$work/edited"; then exit 1; fi
    reject "$derive" source-selections-v1 "$pkg" "$pin" "$work/edited" --build
done
cat "$wire" "$wire" > "$work/twice"
reject "$derive" source-selections-v1 "$pkg" "$pin" "$work/twice" --build-checked
tr -d '\n' < "$wire" > "$work/truncated"
reject "$derive" source-selections-v1 "$pkg" "$pin" "$work/truncated"
sed 's|archive/1 archive-coverage-v151|archive/2 archive-coverage-v152|' "$pin" > "$work/crossed"
reject "$derive" source-selections-v1 "$pkg" "$work/crossed" "$wire"

# Independently rebound source, archive and goal identities. The input
# field can be 1, so the new assertion is false. The projection check
# must leave it open, even with a well-formed method and both digests.
echo 'pub fn check(input: &Holder) { assert input.value == 0; }' > "$pkg/src/value.mkt"
reject "$derive" issue-selections-v1 "$pkg" "$pin"
cat > "$work/false.pin" <<'PIN'
makoto-source-archive/1 archive-coverage-v151 sha256:2e8a84ef44b724cd447893dfcd67a5ed26b54a9165affb16c724ce513a484411 sha256:5512ca04a8e5bb7ee4d1edf73814d09fa7b98f545188671b8b15cc885f364b62 1
PIN
rc=0
"$derive" source-archive-v1 "$pkg" "$work/false.pin" > "$work/coverage" || rc=$?
[ "$rc" = 3 ]
grep -Fxq 'open value::check#s0.assert.1' "$work/coverage"
reject "$derive" issue-selections-v1 "$pkg" "$work/false.pin"
cat > "$work/false.wire" <<'FALSE'
{"base":"sha256:17f1f7898b0aecd3766fd8f9c7a95e8192a8869261e5887feb9c3a991a01e8dd","goal":"sha256:96b0c47461f1b6a7017cc24869c177f1245a9f810d822429f5b3ab9f429d4ea6","id":"value::check#s0.assert.1","profile":"makoto-source-selection/1","method":2}
FALSE
reject "$derive" source-selections-v1 "$pkg" "$work/false.pin" "$work/false.wire"
reject "$derive" source-selections-v1 "$pkg" "$work/false.pin" "$work/false.wire" --build
reject "$derive" source-selections-v1 "$pkg" "$work/false.pin" "$work/false.wire" --build-checked
echo 'Replayed the projection and refused the false assertion, malformed records and crossed profiles.'

# Exercise supplemental methods and a record declaration in the full
# pinned library before the optional, substantially larger Norito run.
library() {
    pkg=$1
    pin=$2
    count=$3
    "$derive" issue-selections-v1 "$pkg" "$pin" > "$work/wire"
    [ "$(wc -l < "$work/wire")" -eq "$count" ]
    [ "$(grep -Fc '"profile":"makoto-source-selection/1"' "$work/wire")" -eq "$count" ]
    "$derive" source-selections-v1 "$pkg" "$pin" "$work/wire"
    "$driver" lock "$pkg" > "$work/lock"
    for mode in build build-checked; do
        "$derive" source-selections-v1 "$pkg" "$pin" "$work/wire" "--$mode" > "$work/verified.c"
        "$driver" "$mode-locked" "$pkg" "$work/lock" > "$work/plain.c"
        cmp "$work/verified.c" "$work/plain.c"
        "${CC:-cc}" -std=c11 -Werror=return-type -DMAKOTO_TEST "$work/verified.c" -o "$work/suite"
        "$work/suite"
    done
}
library "$here/source-pinned/aead" "$here/source-pinned/aead.pin" 54
sed '1d' "$work/wire" > "$work/skipped"
reject "$derive" source-selections-v1 "$pkg" "$pin" "$work/skipped"
{ sed -n '2p' "$work/wire"; sed -n '1p;3,$p' "$work/wire"; } > "$work/reordered"
reject "$derive" source-selections-v1 "$pkg" "$pin" "$work/reordered"
if [ "${3:-}" = full ]; then
    library "$here/norito-pinned/norito" "$here/norito-pinned/source.archive" 2804
fi
