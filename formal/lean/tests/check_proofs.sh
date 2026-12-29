#!/bin/sh
# Compile each independent test package in a clean environment and inspect
# every theorem with tests/audit.lean.in.
set -eu
tests=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
cd "$(dirname "$tests")"
if [ -z "${LEAN_PATH:-}" ]; then exec lake env sh "$tests/check_proofs.sh" "$@"; fi
. "$tests/build.sh"
if [ "$#" -ne 0 ] && { [ "$#" -ne 3 ] || [ "$*" != "$fixed" ]; }; then
    echo "Expected the A1 §1 frontend options: $fixed" >&2
    exit 2
fi
mkdir -p .lake
work=$(mktemp -d "$PWD/.lake/check-XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' INT TERM HUP
export work tests
build_producer
find tests \( -path tests/generated -o -path tests/real \) -prune -o -type f -name '*.lean' -print > "$work/inputs"
for name in Search Transfer Codec Fill Divrem Mask Ledger; do
    if ! grep -q "/$name\.lean$" "$work/inputs"; then
        echo "Missing conformance suite: $name" >&2
        exit 1
    fi
done
{
    printf '%s\0' empty generated exhaustive TerminationRejected TerminationRejectedLet TerminationRejectedMatch
    while IFS= read -r source; do printf '%s\0' "$source"; done < "$work/inputs"
} > "$work/jobs"
xargs -0 -n 1 -P 2 sh "$tests/proof_worker.sh" < "$work/jobs"
