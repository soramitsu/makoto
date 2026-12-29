#!/usr/bin/env bash
# Check the 88 original contracts and the 109 separate false variants.
set -euo pipefail
if [[ $# != 1 || $1 = --help || $1 = -h ]]; then
    echo 'Usage: big_integer_corpus.sh PATH-TO-KAMOTSU'
    [[ $# = 1 ]] || exit 2
    exit 0
fi
case "$1" in
    */*) kamotsu=$(CDPATH='' cd "$(dirname "$1")" && pwd -P)/$(basename "$1") ;;
    *) kamotsu=$(command -v "$1") ;;
esac
here=$(CDPATH='' cd "$(dirname "$0")/big_integer" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/big-integer-corpus.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cd "$tmp"
mkdir -p tool true/src false/src
cp -R "$here/Kamotsu.toml" "$here/src" tool/
cp "$here/cases.txt" .
"$kamotsu" --package "$tmp/tool" build >&2
driver="$tmp/tool/target/debug/big_integer_audit"
"$driver" expand > expanded || { echo "Unrecognized large integer expression" >&2; exit 1; }
"$driver" prepare || { echo "Invalid module or false edit" >&2; exit 1; }

# A coverage command may return nonzero for open goals. Inspect the entire
# report, including the intended refusals, before deciding the outcome.
for suite in true false; do
    report="$tmp/$suite/report.json"
    status=0
    KAMOTSU_EVIDENCE_CACHE=off "$kamotsu" --package "$tmp/$suite" proof-coverage \
        --report "$report" > "$suite.log" 2>&1 || status=$?
    if [[ $status -gt 1 || ! -s $report ]]; then
        tail -c 4000 "$suite.log" >&2
        exit 1
    fi
done
"$driver" check || { echo "Unexpected big integer coverage" >&2; exit 1; }
