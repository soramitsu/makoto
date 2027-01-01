#!/bin/sh
# Prove network ID parser decisions on inputs with independently computed CRCs.
#   check_network_id.sh KAMOTSU PROOFS EXPORT
# EXPORT contains iroha_config and its dependencies, PROOFS is the program of
# ../proofs.sh. The parser and its original test go into a small package with
# the four tests of network_id.mkt.
set -eu
export LC_ALL=C
[ "$#" = 3 ] || { echo "usage: check_network_id.sh KAMOTSU PROOFS EXPORT" >&2; exit 2; }
absolute() { case $1 in /*) echo "$1" ;; *) echo "$PWD/$1" ;; esac; }
tool=$(absolute "$1")
proofs=$(absolute "$2")
export=$(CDPATH='' cd "$3" && pwd -P)
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
. "$here/../prover.sh"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-network.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

# section FILE START END  Print from the line that begins with START up to the
# line that begins with END. The first must occur once.
section() {
    awk -v start="$2" -v end="$3" '
        index($0, start) == 1 { if (found++) exit 1; on = 1 }
        on && index($0, end) == 1 { on = 0; ended = 1 }
        on { print }
        END { if (found != 1 || !ended) exit 1 }' "$1" || { echo "check_network_id.sh: no $2 in $1" >&2; exit 1; }
}
package=$tmp/work/probe
mkdir -p "$package/src"
config=$export/iroha_config
{ sed '/^modules = /,$d' "$config/Kamotsu.toml"; echo 'modules = ["operator_profile", "config_literal", "payload"]'; } > "$package/Kamotsu.toml"
cp "$export/iroha_config_base/src/config_literal.mkt" "$export/iroha_config_base/src/config_literal.spec.mkt" "$package/src/"
{ echo '#[derive(Copy)]'; section "$export/norito/src/payload.spec.mkt" 'pub struct Span {' '}'; echo '}'; } > "$package/src/payload.spec.mkt"
: > "$package/src/payload.mkt"
: > "$package/src/operator_profile.spec.mkt"
stock=operators_select_a_marked_network_identity_with_a_checked_literal
source=$config/src/operator_profile.mkt
{
    section "$source" 'const HASH_TAG:' 'use toml_reader'
    section "$source" 'spec fn digit_value(' 'fn hex('
    section "$source" 'fn network_id(' 'fn raw_peer('
    echo '#[test]'
    section "$source" "fn $stock" '#[test]'
    cat "$here/network_id.mkt"
} > "$package/src/operator_profile.mkt"
(cd "$package" && isolated "$tool" proof-coverage --report "$tmp/coverage.json") > "$tmp/output" || { tail -c 1800 "$tmp/output" >&2; exit 1; }
"$proofs" coverage "$tmp/coverage.json" iroha_config 213 makoto-linear/4
"$proofs" goals "$tmp/coverage.json" iroha_config makoto-linear/4 > "$tmp/goals"
for test in "$stock 1" 'valid_checksum_uppercase 2' 'valid_checksum_lowercase 2' 'valid_checksum_even 2' 'valid_checksum_nonhex 2'; do
    name=${test% *}
    found=$(awk -F '\t' -v item="operator_profile::$name#" 'index($1, item) == 1 && $2 == "assert" { n++ } END { print n + 0 }' "$tmp/goals")
    [ "$found" = "${test##* }" ] || { echo "check_network_id.sh: changed assertions in $name" >&2; exit 1; }
done
echo "Replayed nine network ID assertions, including the four valid checksums."
