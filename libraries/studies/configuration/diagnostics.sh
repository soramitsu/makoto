#!/usr/bin/env bash
# Require every specification check in the tests and examples of the two
# libraries to finish within the default interpreter limits. `kamotsu test`
# accepts a check that ran out of budget. BIN names the toolchain directory.
# TOOLS may name a directory that ../core.sh has filled.
set -euo pipefail
cd "$(dirname "$0")/../../.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
"${PYTHON:-python3}" -B libraries/checkout.py --export-services iroha_config_base "$work/sources"
tools=${TOOLS:-}
if [ -z "$tools" ]; then
    tools=$work/tools
    sh libraries/studies/core.sh "$tools" makotoc cases
fi
# The library, then its numbers of tests and examples together and of checks.
while read -r name cases checks; do
    "$tools/makotoc" emit-core --std std "$work/sources/$name" > "$work/$name.json"
    "$tools/cases" run "$work/$name.json" > "$work/$name.txt"
    awk -F '\t' -v name="$name" -v cases="$cases" -v checks="$checks" '
        NR == 1 && NF == 5 && $1 == "all cases" && $5 == checks " checks held" { n = $2 + $3; read = 1 }
        END {
            if (!read || NR != 1 || n != cases) { print name ": unexpected counts" > "/dev/stderr"; exit 1 }
            print name " passed " cases " cases with " checks " checks held and no unknowns"
        }' "$work/$name.txt" || { cat "$work/$name.txt" >&2; exit 1; }
done <<'EXPECTED'
toml 227 139756
iroha_config_base 250 146625
EXPECTED
