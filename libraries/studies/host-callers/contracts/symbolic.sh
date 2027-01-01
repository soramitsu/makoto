#!/bin/sh
# Exercise each pinned model from a caller that is no test, on arbitrary inputs.
#   symbolic.sh KAMOTSU PROOFS EXPORT NAME [--report FILE] [--release DIRECTORY]
# EXPORT is a linked export of NAME (iroha, iroha_config or iroha_p2p) with its
# contract models, and PROOFS the program of ../../proofs.sh. symbolic.mkt adds a
# private caller for each model to a copy. It calls the model twice and compares
# the return and every write. The goals of the original must stay as they were,
# and every new one must be proved. --report keeps the coverage report.
# --release also verifies an unreviewed release of the copy, repeats the build
# from the lock and saves the release in a new directory. BIN names the toolchain
# directory, or SYMBOLIC the program of symbolic-build.sh.
set -eu
export LC_ALL=C
usage() { echo "usage: symbolic.sh KAMOTSU PROOFS EXPORT NAME [--report FILE] [--release DIRECTORY]" >&2; exit 2; }
[ "$#" -ge 4 ] || usage
absolute() { case $1 in /*) echo "$1" ;; *) echo "$PWD/$1" ;; esac; }
tool=$(absolute "$1")
proofs=$(absolute "$2")
export=$(CDPATH='' cd "$3" && pwd -P)
name=$4
shift 4
report=
saved=
while [ "$#" -gt 0 ]; do
    [ "$#" -ge 2 ] || usage
    case $1 in
        --report) report=$(absolute "$2") ;;
        --release) saved=$(absolute "$2") ;;
        *) usage ;;
    esac
    shift 2
done
fail() { echo "symbolic.sh: $name $1" >&2; exit 1; }
[ -z "$saved" ] || [ ! -e "$saved" ] || fail "needs a new directory for the release"
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
policy=
case $name in
    iroha) grants='alloc net rand time'; policy=$here/../diagnostics/client-policy.toml ;;
    iroha_p2p) grants='alloc fs net rand time' ;;
    iroha_config) grants='alloc fs' ;;
    *) usage ;;
esac
. "$here/../../prover.sh"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-symbolic.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
sum() { digest=$(shasum -a 256); echo "${digest%% *}"; }
pinned() { "$proofs" member "$here/inventory.json" "$name" "$1"; }

symbolic=${SYMBOLIC:-$tmp/symbolic}
[ -n "${SYMBOLIC:-}" ] || sh "$here/symbolic-build.sh" "$symbolic"
copy_packages "$export" "$tmp/pairs"
package=$tmp/pairs/$name
[ -d "$package" ] || fail "is not in the export"
(cd "$package" && isolated "$tool" --message-format json check) > "$tmp/check" 2> "$tmp/errors" ||
    { tail -c 1800 "$tmp/check" >&2; fail "is not accepted by the prover"; }
sources=$(sed -n 's/.*"kind":"check".*"sources":"\([^"]*\)".*/\1/p' "$tmp/check")
[ "$sources" = "$(pinned strengthened)" ] || fail "is not the pinned export with contract models"

# The callers go behind the implementation, those of its specification last.
: > "$tmp/items"
for source in "$tmp"/pairs/*/src/*.mkt; do
    grep -qF '#[contract_model(' "$source" || continue
    target=$source
    case $source in *.spec.mkt) target=${source%.spec.mkt}.mkt ;; esac
    [ -f "$target" ] || fail "has no implementation for $source"
    "$symbolic" "$source" "$here/models.tsv" > "$tmp/callers"
    cat "$tmp/callers" >> "$target"
    module=${target##*/}
    sed -n "s/^fn \(symbolic_pair_[A-Za-z0-9_]*\)(.*/${module%.mkt}::\1/p" "$tmp/callers" >> "$tmp/items"
done
callers=$(($(wc -l < "$tmp/items")))
[ "$callers" = "$(pinned functions)" ] && [ -z "$(sort "$tmp/items" | uniq -d)" ] || fail "has other model declarations"

if [ -n "$saved" ]; then
    mkdir "$tmp/cache"
    sh "$here/../../qualify.sh" "$tool" "$proofs" "$package" - - --grants "$grants" --policy "${policy:-$package/Kotowari.toml}" \
        --cache "$tmp/cache"
else
    (cd "$package" && isolated "$tool" proof-coverage --report "$tmp/pairs/coverage.json") > "$tmp/output" 2>&1 ||
        { tail -c 1800 "$tmp/output" >&2; fail "has no coverage report"; }
fi
[ -z "$report" ] || cp "$tmp/pairs/coverage.json" "$report"
"$proofs" goals "$tmp/pairs/coverage.json" "$name" makoto-linear/4 | tail -n +2 > "$tmp/goals"
: > "$tmp/original"
: > "$tmp/added"
awk -F '\t' -v original="$tmp/original" -v added="$tmp/added" '
    FNR == NR { items[$1] = 1; next }
    { split($1, id, "#"); print > (id[1] in items ? added : original) }' "$tmp/items" "$tmp/goals"
[ "$(($(wc -l < "$tmp/original")))" = "$(pinned total)" ] &&
    [ "$(cut -f 1,2 "$tmp/original" | sum)" = "$(pinned ordered_ids_and_classes)" ] || fail "changed the original goals"
awk -F '\t' '$4 != "replayed" { print "open goal " $1; bad = 1 } END { exit bad }' "$tmp/goals" >&2 ||
    fail "has unproved goals with the symbolic callers"
awk -F '\t' '$2 == "assert" { print $1 }' "$tmp/added" | sed 's/#.*//' | sort > "$tmp/asserted"
sort "$tmp/items" | cmp -s - "$tmp/asserted" || fail "needs one assertion for every model"
selector=makoto-linear/4-symbolic-models/1
awk -F '\t' -v selector="$selector" '$5 != "makoto-linear/4" && $5 != selector { print $5 " for " $1; bad = 1 }
    END { exit bad }' "$tmp/added" >&2 || fail "has a caller with another kind of proof"
awk -F '\t' -v selector="$selector" '$2 == "assert" && $5 == selector { print $1 }' "$tmp/added" | sort > "$tmp/selected"
[ -s "$tmp/selected" ] && [ "$(sum < "$tmp/selected")" = "$(pinned symbolic_assertions_sha256)" ] ||
    fail "has other symbolic assertions"
echo "$name replayed $(($(wc -l < "$tmp/added"))) extra obligations across $callers callers," \
    "$(($(wc -l < "$tmp/selected"))) assertions used the symbolic selector"
if [ -n "$saved" ]; then
    mkdir "$saved"
    cp -R "$package/target/release/" "$saved/"
    cp "$package/Kamotsu.lock" "$saved/"
fi
