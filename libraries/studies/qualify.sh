#!/bin/sh
# Test an exported package, measure its proofs, make a release, verify it and
# repeat the build from the lock.
#   qualify.sh KAMOTSU PROOFS PACKAGE GOALS CASES [OPTION...]
# KAMOTSU is the prover and PROOFS the program of proofs.sh. PACKAGE is a
# disposable export with its dependencies beside it. GOALS and CASES are the
# numbers of proof goals and of tests with examples that it must have. With -
# for GOALS the caller compares coverage.json itself, and with - for CASES no
# test runs.
#   --profile NAME   the proof profile (makoto-linear/4)
#   --grants WORDS   the capabilities between spaces (none)
#   --tests NUMBER   how many of the cases are tests (any)
#   --world FILE     the world of the tests
#   --policy FILE    the verification policy (Kotowari.toml of the package, if any)
#   --review FILE    write the review file and compare it with the release
#   --cache DIR      reuse witnesses of this directory in tests and builds
#   --native         run the cases as native code too
#   --sanitize       and with the address and thread sanitizers
# It leaves coverage.json and the first build in `first` beside the package.
set -eu
export LC_ALL=C
usage() { echo "usage: qualify.sh KAMOTSU PROOFS PACKAGE GOALS CASES [OPTION...]" >&2; exit 2; }
[ "$#" -ge 5 ] || usage
absolute() { case $1 in /*) echo "$1" ;; *) echo "$PWD/$1" ;; esac; }
tool=$(absolute "$1")
proofs=$(absolute "$2")
package=$(CDPATH='' cd "$3" && pwd -P)
goals=$4
cases=$5
shift 5
profile=makoto-linear/4
grants=-
tests=-
world=
policy=
review=
cache=off
modes=interpreter
while [ "$#" -gt 0 ]; do
    case $1 in
        --native) modes='interpreter native'; shift; continue ;;
        --sanitize) modes='interpreter native asan tsan'; shift; continue ;;
    esac
    [ "$#" -ge 2 ] || usage
    case $1 in
        --profile) profile=$2 ;;
        --grants) grants=$2 ;;
        --tests) tests=$2 ;;
        --world) world=$2 ;;
        --policy) [ -f "$2" ] || { echo "no policy $2" >&2; exit 1; }; policy=$(absolute "$2") ;;
        --review) review=$(absolute "$2") ;;
        --cache) cache=$(absolute "$2") ;;
        *) usage ;;
    esac
    shift 2
done
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
. "$here/prover.sh"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-qualify.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

name=${package##*/}
export=${package%/*}
release=$package/target/release
for path in "$export/first" "$release"; do
    [ ! -e "$path" ] || { echo "$path exists: use a new export" >&2; exit 1; }
done

# run NAME ARGUMENT...  Run one command in the package and keep its answer.
run() {
    answer=$tmp/$1.rows
    shift
    case $1 in verify|proof-coverage) saved=off ;; *) saved=$cache ;; esac
    (cd "$package" && isolated env KAMOTSU_EVIDENCE_CACHE="$saved" "$tool" --message-format json "$@") \
        > "$answer" 2> "$tmp/errors" || {
        echo "$name: kamotsu $* failed" >&2
        tail -c 1800 "$answer" >&2
        tail -c 600 "$tmp/errors" >&2
        exit 1
    }
}

verify() {
    run verify verify --unreviewed ${policy:+--policy "$policy"} "$release/$name.ofuda" "$release/$name"
    if ! grep '"kind":"verify"' "$tmp/verify.rows" | grep -q '"outcome":"accepted"'; then
        echo "$name: the verifier did not accept the release" >&2
        exit 1
    fi
}

# The digests of the lock and of every file of the release. target/release is a link.
snapshot() { (cd "$package" && find Kamotsu.lock target/release/ -type f -exec shasum -a 256 {} + | sort -k 2); }

run check check
if [ -n "$review" ]; then
    run review review --write "$review"
    "$proofs" review "$tmp/review.rows" "$tmp/check.rows" "$review"
fi
if [ "$cases" != - ]; then
    set -- test
    [ -z "$world" ] || set -- "$@" --world "$world"
    case $modes in *native*) set -- "$@" --native ;; esac
    case $modes in *asan*) set -- "$@" --sanitize ;; esac
    run test "$@"
    # shellcheck disable=SC2086
    "$proofs" cases "$tmp/test.rows" "$cases" "$tests" $modes
fi

run coverage proof-coverage --report "$export/coverage.json"
if [ "$goals" = - ]; then
    "$proofs" goals "$export/coverage.json" "$name" "$profile" > "$tmp/goals"
    goals=$(($(wc -l < "$tmp/goals") - 1))
fi
"$proofs" coverage "$export/coverage.json" "$name" "$goals" "$profile"
run build build --release --unreviewed
[ -n "$policy" ] || [ ! -f "$package/Kotowari.toml" ] || policy=$package/Kotowari.toml
verify
if [ -L "$release/$name.evidence" ] || [ -n "$(find "$release/$name.evidence" ! -type f ! -type d)" ]; then
    echo "$name: the evidence is not a directory of regular files" >&2
    exit 1
fi
"$proofs" receipt "$export/coverage.json" "$name" "$goals" "$profile" "$grants" \
    "$release/$name.ofuda" "$release/$name.evidence" "$tmp/check.rows"
snapshot > "$tmp/before"
files=$(($(wc -l < "$tmp/before")))
[ "$files" -ge 4 ] || { echo "$name: no release files to compare" >&2; exit 1; }
mv "$package/target" "$export/first"
run rebuild build --release --locked --unreviewed
snapshot > "$tmp/after"
cmp "$tmp/before" "$tmp/after" || { echo "$name: the locked rebuild changed the lock or the release" >&2; exit 1; }
verify
[ "$cases" = - ] || tested=" passed $cases cases in $(echo "$modes" | sed 's/ /, /g'),"
echo "$name${tested:-} verified $goals obligations and reproduced $files files"
