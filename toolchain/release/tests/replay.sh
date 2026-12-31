#!/bin/sh
# Without a proof checker no release is accepted, assembled or published.
# usage: replay.sh PROGRAM NEW_DIRECTORY
# PROGRAM is toolchain/release/main.mkt with the rel_replay.mkt beside it, not
# the test program that reads recorded answers. verify.sh describes the inputs.
set -eu
program=$(CDPATH='' cd "$(dirname "$1")" && pwd -P)/$(basename "$1")
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
mkdir "$2"
cd "$2"
a=ea4a6c63e29c520abef5507b132ec5f9954776aebebe7b92421eea691446d22c
b=1398f62c6d1a457c51ba6a4b5f3dbd2f69fca93216218dc8997e416bd17d93ca
printf "[specification]\nreview_attestations = 2\nreviewers = ['ed25519:%s','ed25519:%s']\n" $a $b > two.toml
printf '[policy]\nallow_partial = true\n[specification]\nreview_attestations = 0\n' > partial.toml
gzip -dc "$here/tiny/tiny.gz" > tiny
echo null > library
cp "$here/rates/core.json" rates
cases=0
fail() { cat answer errors >&2; echo "replay.sh: $*" >&2; exit 1; }

# stops STATUS COMMAND ... : it ends with this status and accepts nothing.
stops() {
    wanted=$1
    shift
    status=0
    "$program" --json "$@" > answer 2> errors || status=$?
    [ "$status" -eq "$wanted" ] || fail "status $status instead of $wanted from $*"
    if grep -q 'accepted\|"outcome"' answer; then fail "a verdict from $*"; fi
    cases=$((cases+1))
}
unproved() {
    stops 3 "$@"
    grep -q '"code":"K0101".*cannot replay the selected evidence: this program has no proof checker for makoto-linear/' answer || fail "no reason from $*"
}

for recorded in no yes; do
    set --
    [ "$recorded" = no ] || set -- --outcomes "$here/rates/outcomes.json"
    in=$here/rates
    unproved verify "$in/rates.ofuda" rates "$in/package.json" "$in/core.json" "$in/goals.json" "$in/toolchain.json" \
        --policy two.toml --reviews "$in/approvals" "$@"
    unproved assemble "$in/package.json" "$in/core.json" "$in/goals.json" "$in/toolchain.json" library "$in/core.json" \
        --policy two.toml --reviews "$in/approvals" "$@"
    [ "$recorded" = no ] || set -- --outcomes "$here/tiny/outcomes.json"
    in=$here/tiny
    unproved verify "$in/tiny.ofuda" tiny "$in/package.json" "$in/core.json" "$in/goals.json" "$in/toolchain.json" "$in/native.json" tiny \
        --policy partial.toml --unreviewed "$@"
    unproved verify "$in/tiny.ofuda" tiny "$in/package.json" "$in/core.json" "$in/goals.json" "$in/toolchain.json" \
        --policy partial.toml --unreviewed "$@"
    rm -rf root
    mkdir root
    unproved release root "$in/package.json" "$in/core.json" "$in/goals.json" "$in/toolchain.json" "$in/native.json" tiny "$in/plans.json" \
        "$in/tiny.evidence" --unreviewed "$@"
    [ -z "$(ls root)" ] || fail "an unproved release left files"
done

# What comes before the replay is still refused as such.
in=$here/tiny
z=0000000000000000000000000000000000000000000000000000000000000000
sed "s/\"core\":\"sha256:[0-9a-f]*\"/\"core\":\"sha256:$z\"/" "$in/tiny.ofuda" > other.ofuda
cp -R "$in/tiny.evidence" other.evidence
stops 1 verify other.ofuda tiny "$in/package.json" "$in/core.json" "$in/goals.json" "$in/toolchain.json" "$in/native.json" tiny --policy partial.toml --unreviewed
grep -q 'refused at verification step 4' answer || fail "a changed certificate is not refused at step 4"
cp "$in/tiny.ofuda" other.ofuda
rm "other.evidence/$(ls other.evidence | sed -n 1p)"
stops 1 verify other.ofuda tiny "$in/package.json" "$in/core.json" "$in/goals.json" "$in/toolchain.json" "$in/native.json" tiny --policy partial.toml --unreviewed
grep -q 'refused at verification step 5' answer || fail "missing evidence is not refused at step 5"
echo "unproved: $cases cases"
