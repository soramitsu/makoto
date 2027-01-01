#!/bin/sh
# The same Makoto parser selects the proof command and checks the pin.
set -eu
export LC_ALL=C
derive=$1
here=$(CDPATH= cd "$(dirname "$0")" && pwd)
. "$here/profile-revisions.sh"
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-selection-plan.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
a=0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef
b=ffeeddccbbaa99887766554433221100ffeeddccbbaa99887766554433221100
c=abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789
pin=$work/pin
check() {
    printf '%s makoto-seed/1 sha256:%s\n' "$1" "$a" > "$work/expected"
    "$derive" selection-plan-v1 "$pin" > "$work/plan"
    cmp "$work/expected" "$work/plan"
    "$derive" selection-lock-v1 "$pin" > "$work/lock"
    printf 'makoto-seed/1 sha256:%s\n' "$a" | cmp - "$work/lock"
}
reject() {
    want=$1
    shift
    status=0
    "$derive" selection-plan-v1 "$@" > "$work/plan" 2> "$work/err" || status=$?
    if [ "$status" != "$want" ] || [ -s "$work/plan" ]; then
        echo "Expected $want and empty output for $*" >&2
        exit 1
    fi
}
version=0
for coverage in $archive_profiles; do
    version=$((version + 1))
    printf 'makoto-source-archive/%d archive-coverage-v%d sha256:%s sha256:%s 100\n' "$version" "$coverage" "$a" "$b" > "$pin"
    check "selections-v$version"
done
archives=$version
sed 's/ 100$/ 18446744073709551616/' "$pin" > "$work/overflow"
reject 1 "$work/overflow"
sed 's/ 100$/ sha256:'"$c"' 100/' "$pin" > "$work/extra"
reject 1 "$work/extra"
version=0
for coverage in $model_profiles; do
    version=$((version + 1))
    printf 'makoto-source-model/%d archive-coverage-v%d sha256:%s sha256:%s sha256:%s 19\n' "$version" "$coverage" "$a" "$b" "$c" > "$pin"
    check "model-selections-v$version"
done
# Mutate the actual last model so a new revision cannot silently turn
# one of these controls into a copy of the valid plan.
for edit in 's/ 19$/ 019/' 's/ 19$/ 0/' 's/ 19$/ 19 /' 's/ 19$/ /' \
    "s@model/$version@model/0$version@" "s@model/$version@model/$((version + 1))@" \
    "s/v$coverage/v$((coverage - 1))/" 's/ sha256:/  sha256:/' \
    's/sha256:/sha256:A/' 's/abcdef/ABCDEF/' 's/ sha256:[a-f0-9]* 19$/ 19/' 'p'; do
    sed "$edit" "$pin" > "$work/invalid"
    if cmp -s "$pin" "$work/invalid"; then
        echo "Plan mutation had no effect with $edit" >&2
        exit 1
    fi
    reject 1 "$work/invalid"
done
printf '%s' "$(cat "$pin")" > "$work/short"
reject 1 "$work/short"
reject 1 "$work/missing"
reject 2 "$pin" --build
reject 2
echo "Makoto selected all $archives archive and $version model versions and rejected malformed plans."
