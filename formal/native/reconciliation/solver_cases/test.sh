#!/bin/sh
# usage: test.sh Z3 [EXECUTABLE]
# Read 89 expressions and compare their graphs, values and simplified
# forms with those of z3py. Then change the solver's answers.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
if [ "$#" -lt 1 ]; then
    echo 'usage: test.sh Z3 [EXECUTABLE]' >&2
    exit 2
fi
z3=$1
tmp=$(mktemp -d)
finished=
trap 'status=$?; rm -rf "$tmp"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
bin=${2:-$tmp/solver_cases}
if [ "$#" = 1 ]; then
    sh "$here/../../toolchain.sh" --ordinary "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$here" "$bin" >&2
fi
run=$here/../solver_terms/run.sh
gzip -dc "$here/fixtures/cases.json.gz" >"$tmp/cases.json"
gzip -dc "$here/fixtures/rows.gz" >"$tmp/expected"
sh "$run" "$z3" "$bin" "$tmp/cases.json" "$tmp/rows"
# The first line holds the solver version.
sed 1d "$tmp/rows" | cmp - "$tmp/expected"

refuse() {
    rm -f "$tmp/rows"
    code=0
    sh "$run" "$1" "$bin" "$2" "$tmp/rows" 2>"$tmp/reason" || code=$?
    test "$code" = 1
    test ! -e "$tmp/rows"
}
# An error, an unknown operator or an unfinished reply must not count.
printf '%s\n' '#!/bin/sh' 'while IFS= read -r line; do' \
    'case $line in *get-info*) echo "(:version \"0\")";; *simplify*) echo "(error no)";; esac' \
    'done' >"$tmp/broken"
sed 's/(error[^)]*)/(mystery x)/' "$tmp/broken" >"$tmp/unknown"
sed 's/(error[^)]*)"/(bvadd"; exit/' "$tmp/broken" >"$tmp/open"
chmod +x "$tmp/broken" "$tmp/unknown" "$tmp/open"
for other in broken unknown open; do refuse "$tmp/$other" "$tmp/cases.json"; done
printf '%s\n' '[[["a",8,1]],["(bvadd a b)"]]' >"$tmp/free.json"
refuse "$z3" "$tmp/free.json"
printf '%s\n' '[[["a",8,1],["b",9,1]],["(bvadd a b)"]]' >"$tmp/widths.json"
refuse "$z3" "$tmp/widths.json"
echo 'solver terms: ok'
finished=yes
