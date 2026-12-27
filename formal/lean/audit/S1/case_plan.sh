#!/bin/sh
# Read the batch of fixture descriptors on stdin. Don't publish any plan
# until all families, including their counterexample counts, have passed.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/s1-plan.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/fixtures"
cp -R "$here/case_plan/Kamotsu.toml" "$here/case_plan/src" "$tmp/"
"${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
"$tmp/target/debug/case_plan" "$tmp/fixtures" > "$tmp/plan"
cat "$tmp/plan"
