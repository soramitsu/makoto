#!/bin/sh
# Check that the verifier refuses a false certificate with a valid address.
#   zero.sh KAMOTSU PROOFS PACKAGE GOAL
# PACKAGE holds a verified release. GOAL is one of its goals with weights and a
# certificate of its own. The first row of weights becomes zero in a copy.
set -eu
export LC_ALL=C
[ "$#" = 4 ] || { echo "usage: zero.sh KAMOTSU PROOFS PACKAGE GOAL" >&2; exit 2; }
absolute() { case $1 in /*) echo "$1" ;; *) echo "$PWD/$1" ;; esac; }
tool=$(absolute "$1")
proofs=$(absolute "$2")
package=$(CDPATH='' cd "$3" && pwd -P)
goal=$4
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
. "$here/prover.sh"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-zero.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

name=${package##*/}
policy=
[ ! -f "$package/Kotowari.toml" ] || policy=$package/Kotowari.toml
release=$tmp/release
mkdir "$release"
(cd "$package/target/release/" && tar -cf - .) > "$tmp/release.tar"
tar -xf "$tmp/release.tar" -C "$release"

verify() {
    status=0
    (cd "$package" && isolated "$tool" --message-format json verify --unreviewed ${policy:+--policy "$policy"} \
        "$release/$name.ofuda" "$release/$name") > "$tmp/answer" 2> "$tmp/errors" || status=$?
}
verify
if [ "$status" != 0 ] || ! grep '"kind":"verify"' "$tmp/answer" | grep -q '"outcome":"accepted"'; then
    echo "$name: the copied release was not accepted" >&2
    exit 1
fi
"$proofs" zero "$release/$name.ofuda" "$release/$name.evidence" "$goal" "$tmp/ofuda" > "$tmp/witness" 2> "$tmp/names" || {
    cat "$tmp/names" >&2
    exit 1
}
read -r old new < "$tmp/names"
unlink "$release/$name.evidence/$old"
[ ! -e "$release/$name.evidence/$new" ] || { echo "the changed certificate exists already" >&2; exit 1; }
mv "$tmp/witness" "$release/$name.evidence/$new"
mv "$tmp/ofuda" "$release/$name.ofuda"
verify
"$proofs" rejected "$status" "$tmp/answer" "$goal"
echo "$goal rejected zero weights with K0207"
