#!/bin/sh
# Check that the prover refuses an executable call to a specification function.
#   roster.sh KAMOTSU PROOFS PACKAGE
# PACKAGE is an exported client or peer beside its dependencies, and PROOFS the
# program of ../../proofs.sh. The empty roster in the counterexample of
# epoch_boundary::successor must stay specification-only.
set -eu
export LC_ALL=C
[ "$#" = 3 ] || { echo "usage: roster.sh KAMOTSU PROOFS PACKAGE" >&2; exit 2; }
absolute() { case $1 in /*) echo "$1" ;; *) echo "$PWD/$1" ;; esac; }
# shellcheck disable=SC2034
tool=$(absolute "$1")
proofs=$(absolute "$2")
package=$(CDPATH='' cd "$3" && pwd -P)
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
. "$here/../../prover.sh"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-roster.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

copy_packages "${package%/*}" "$tmp/work"
source=$tmp/work/iroha_data_model/src/epoch_boundary.mkt
guard='    if incumbent.height > u64::MAX - 2 {'
line=$(grep -nxF "$guard" "$source" | cut -d : -f 1)
case $line in ''|*[!0-9]*) echo "roster.sh: review the successor entry guard" >&2; exit 1 ;; esac
cp "$source" "$tmp/original"
awk -v line="$line" 'NR == line { print "    let unchecked = qc_wire::vacant(incumbent);" } { print }' "$tmp/original" > "$source"
prove "$tmp/work/${package##*/}" epoch_boundary::successor "$tmp/answer"
# shellcheck disable=SC2154
"$proofs" refused "$status" "$tmp/answer" E0600 "src/epoch_boundary.mkt:$line" vacant
echo "E0600 rejected an executable call to qc_wire::vacant"
