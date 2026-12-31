#!/bin/sh
# Assemble the certificates of two releases from their inputs.
# usage: assemble.sh PROGRAM NEW_DIRECTORY
# The last Rust kamotsu that signed releases wrote both certificates. The
# inputs are described in verify.sh.
set -eu
program=$(CDPATH='' cd "$(dirname "$1")" && pwd -P)/$(basename "$1")
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
mkdir "$2"
cd "$2"
a=ea4a6c63e29c520abef5507b132ec5f9954776aebebe7b92421eea691446d22c
b=1398f62c6d1a457c51ba6a4b5f3dbd2f69fca93216218dc8997e416bd17d93ca
printf "[specification]\nreview_attestations = 2\nreviewers = ['ed25519:%s','ed25519:%s']\n" $a $b > two.toml
echo null > library
gzip -dc "$here/tiny/tiny.gz" > tiny

assemble() {
    in=$here/$1
    shift
    "$program" assemble "$in/package.json" "$in/core.json" "$in/goals.json" "$in/toolchain.json" --outcomes "$in/outcomes.json" "$@"
}
same() { cmp "$1" "$2" || { echo "assemble.sh: $1 differs from $2" >&2; exit 1; }; }

# The artifact of a library is its Core.
assemble rates library "$here/rates/core.json" --policy two.toml --reviews "$here/rates/approvals" > rates.ofuda 2> reviews
grep -q 'verified 2 signed review(s)' reviews
same rates.ofuda "$here/rates/rates.ofuda"
assemble tiny "$here/tiny/native.json" tiny > tiny.ofuda
same tiny.ofuda "$here/tiny/tiny.ofuda"

# Without its reviews the library does not meet the policy of its package.
if assemble rates library "$here/rates/core.json" > open.ofuda 2> reasons; then echo "assemble.sh: accepted without reviews" >&2; exit 1; fi
grep -q '^error\[O0915\]' reasons
sed 's/"verdict":"pass"/"verdict":"fail"/' "$here/rates/rates.ofuda" > failed.ofuda
same open.ofuda failed.ofuda

# Outcomes for other goals than the list has are no input.
echo '[]' > none
if "$program" assemble "$here/tiny/package.json" "$here/tiny/core.json" "$here/tiny/goals.json" "$here/tiny/toolchain.json" \
    --outcomes none "$here/tiny/native.json" tiny > none.ofuda 2> err; then echo "assemble.sh: assembled without outcomes" >&2; exit 1; fi
[ -s err ] && [ ! -s none.ofuda ]
echo "assembled: 3 certificates"
