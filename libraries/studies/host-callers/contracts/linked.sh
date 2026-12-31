#!/bin/sh
# Check a release of a linked host program against its pinned contract study.
#   linked.sh KAMOTSU PROOFS EXPORT NAME [REVIEW]
# EXPORT is a directory that ../../qualify.sh has just filled for NAME: iroha,
# iroha_config or iroha_p2p. REVIEW is the unsigned review file from there. The
# source tree, the goals and the contract model proofs must be those of
# inventory.json, and the lock must belong to the receipt. For iroha_config the
# settings model must also fail in each of three false versions, and for iroha
# the default policy must refuse the four capabilities of the client.
set -eu
export LC_ALL=C
[ "$#" = 4 ] || [ "$#" = 5 ] || { echo "usage: linked.sh KAMOTSU PROOFS EXPORT NAME [REVIEW]" >&2; exit 2; }
absolute() { case $1 in /*) echo "$1" ;; *) echo "$PWD/$1" ;; esac; }
tool=$(absolute "$1")
proofs=$(absolute "$2")
export=$(CDPATH='' cd "$3" && pwd -P)
name=$4
review=${5:+$(absolute "$5")}
case $name in iroha|iroha_config|iroha_p2p) ;; *) echo "linked.sh: no study of $name" >&2; exit 2 ;; esac
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
. "$here/../../prover.sh"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-linked.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "linked.sh: $name $1" >&2; exit 1; }
sum() { digest=$(shasum -a 256); echo "${digest%% *}"; }
pinned() { "$proofs" member "$here/inventory.json" "$name" "$1"; }

package=$export/$name
release=$package/target/release
# The first line is the source tree and each other line a goal.
"$proofs" goals "$export/coverage.json" "$name" makoto-linear/4 > "$tmp/report"
tail -n +2 "$tmp/report" > "$tmp/goals"
total=$(($(wc -l < "$tmp/goals")))
[ "$(head -n 1 "$tmp/report")" = "$(pinned strengthened)" ] || fail "has another source tree than the strengthened study"
[ "$total" = "$(pinned total)" ] && [ "$(cut -f 1,2 "$tmp/goals" | sum)" = "$(pinned ordered_ids_and_classes)" ] ||
    fail "has other goals than the strengthened study"
# No test may be closed by reduction, and no goal by finite contracts.
awk -F '\t' '
    $4 != "replayed" { print "open goal " $1; bad = 1 }
    $6 == "closed_test" || $7 != "-" { print "closed test reduction for " $1; bad = 1 }
    $5 == "makoto-linear/4-finite-contracts/1" { print "finite contract evidence for " $1; bad = 1 }
    $5 == "makoto-linear/4-contract-models/1" && ($2 != "assert" || $6 != "direct") { print "other model preparation for " $1; bad = 1 }
    END { exit bad }' "$tmp/goals" >&2 || fail "has an unexpected proof"
# This binds the ordered model proofs, including calls that a model covers since.
awk -F '\t' '$5 == "makoto-linear/4-contract-models/1" { print $1 }' "$tmp/goals" > "$tmp/models"
models=$(($(wc -l < "$tmp/models")))
[ "$models" = "$(pinned model_proofs)" ] && [ "$(sum < "$tmp/models")" = "$(pinned model_ids_sha256)" ] ||
    fail "has other contract model proofs"
"$proofs" lock "$release/$name.ofuda" "$package/Kamotsu.lock" 2 4
if [ -n "$review" ]; then
    # A consistent subject is no approval.
    "$proofs" subject "$review" "$release/$name.ofuda" "$package/Kamotsu.lock" "$export"
    echo "$name has a consistent unsigned review subject"
fi
echo "$name matched $total obligations and $models contract model proofs"
for path in "$package/Kamotsu.lock" "$release/$name.ofuda" "$release/$name"; do
    echo "$(sum < "$path") ${path##*/}"
done

if [ "$name" = iroha_config ]; then
    # Four assertions of one test depend on the model of the initial settings.
    copy_packages "$export" "$tmp/work"
    source=$tmp/work/iroha_config/src/operator_profile.mkt
    test=configured_staking_commit_and_lease_controls
    item=operator_profile::$test
    cp "$source" "$tmp/original"
    probe() { prove "$tmp/work/iroha_config" "$item" "$tmp/$1"; }
    probe original
    "$proofs" outcome --rows "$tmp/original" "$item" "$status" "$tmp/original" - -
    awk -F '"id":"' '/"kind":"obligation"/ { split($2, id, "\""); print id[1] }' "$tmp/original" > "$tmp/ids"
    printf "$item#s%s.assert.1\n" 8 9 10 16 | cmp -s - "$tmp/ids" || fail "has other assertions on the settings"
    # Drop the line with the model above the function.
    awk '
        /^fn initial\(/ { if (held !~ /^#\[contract_model\("sha256:[0-9a-f]*"\)\]$/) exit 1; found++; held = $0; next }
        NR > 1 { print held }
        { held = $0 }
        END { print held; if (found != 1) exit 1 }' "$tmp/original" > "$source" || fail "has no model of the initial settings"
    probe removed
    "$proofs" outcome --rows "$tmp/original" "$item" "$status" "$tmp/removed" - \
        's8.assert.1 s9.assert.1 s10.assert.1 s16.assert.1' 'the model of initial'
    lease='s.policy.lease_drain_ms == 100'
    "$proofs" edit "$tmp/original" "$test" "${lease}1;" "${lease}2;" > "$source"
    probe wrong
    "$proofs" outcome --rows "$tmp/original" "$item" "$status" "$tmp/wrong" - s8.assert.1 "${lease}1;"
    "$proofs" edit "$tmp/original" initial 'let backend = b"pipa-r/pasta";' 'let backend = b"pipa-r/pastx";' > "$source"
    probe false
    "$proofs" refused "$status" "$tmp/false" U0009 - operator_profile::initial
    echo "A changed initial implementation was refused with U0009"
elif [ "$name" = iroha ]; then
    status=0
    (cd "$package" && isolated "$tool" --message-format json verify --unreviewed "$release/$name.ofuda" "$release/$name") \
        > "$tmp/answer" 2> "$tmp/errors" || status=$?
    # shellcheck disable=SC2016
    "$proofs" refused "$status" "$tmp/answer" O0916 - '`alloc`' '`net`' '`rand`' '`time`'
    echo "The default policy refused alloc, net, rand and time with O0916"
fi
