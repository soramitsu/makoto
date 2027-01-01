#!/bin/sh
# Read a reduced model and compare every report with the retired script.
# Then change one line at a time and compare each report or refusal.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
# macOS sh can leave with status 0 after an unset variable.
finished=
trap 'status=$?; rm -rf "$tmp"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    reader=$tmp/target/debug/runtime_sites
else
    reader=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
digest() {
    if command -v sha256sum >/dev/null; then sha256sum | cut -c1-64
    else shasum -a 256 | cut -c1-64
    fi
}
fixtures=$here/fixtures
cd "$tmp"
for name in model.c cells.c rows.json; do gzip -dc "$fixtures/$name.gz" >"$name"; done
cp "$fixtures/guards.sail" sail.c

"$reader" rows model.c | cmp - rows.json
"$reader" report model.c sail.c | cmp - "$fixtures/report.json"
"$reader" model.c sail.c >both
cat "$fixtures/report.json" "$fixtures/controls.json" | cmp - both
"$reader" aliases cells.c | cmp - "$fixtures/aliases.json"

# Change FILE CASES INDEX writes a copy of the file with one edit: the
# first changed line from zero, the number of removed lines, new lines.
change() {
    jq -Rsj --argjson i "$3" --slurpfile c "$2" '($c[0][$i].edit|.[-3:]) as $e | split("\n")
        | .[0:$e[0]]+$e[2]+.[$e[0]+$e[1]:] | join("\n")' "$1" >changed.c
    if cmp -s "$1" changed.c; then echo "case $3 has no change" >&2; exit 1; fi
}
# answer REFUSED WANTED OWN COMMAND: a refusal prints nothing but its reason.
# The retired script had no reason of its own for some malformed text. There
# WANTED is empty and OWN is the reason of this package.
# The callers test the status, so each step has to return its failure.
answer() {
    if [ "$1" = true ]; then
        wanted=${2:-$3}
        shift 3
        code=0
        "$reader" "$@" >partial 2>reason || code=$?
        test "$code" = 1 && test ! -s partial && test -s reason || return 1
        test -n "$wanted" && printf '%s\n' "$wanted" | cmp - reason
    else
        wanted=$2
        shift 3
        "$reader" "$@" >answered || return 1
        test "$(digest <answered)" = "$wanted"
    fi
}
cases=$fixtures/cases.json
n=0
while [ "$n" -lt "$(jq length "$cases")" ]; do
    file=$(jq -r --argjson i "$n" '.[$i].edit[0]' "$cases").c
    change "$file" "$cases" "$n"
    set -- model.c sail.c
    if [ "$file" = model.c ]; then set -- changed.c sail.c; else set -- model.c changed.c; fi
    field() { jq -r --argjson i "$n" ".[\$i]$1" "$cases"; }
    { answer "$(field '.refused[0]')" "$(field .rows)" "$(field '.own[0]//""')" rows "$1" &&
      answer "$(field '.refused[1]')" "$(field .report)" "$(field '.own[1]//""')" report "$@"; } ||
        { echo "case $n differs" >&2; exit 1; }
    n=$((n+1))
done
test "$n" -gt 0
total=$n
# The script read a parameter list on two lines and then refused a call
# with another number of arguments. Its text is in "original".
cases=$fixtures/aliases.cases.json
n=0
while [ "$n" -lt "$(jq length "$cases")" ]; do
    change cells.c "$cases" "$n"
    answer "$(jq --argjson i "$n" '.[$i].refused' "$cases")" "$(jq -r --argjson i "$n" '.[$i].answer' "$cases")" \
        "$(jq -r --argjson i "$n" '.[$i].own//""' "$cases")" aliases changed.c || { echo "alias case $n differs" >&2; exit 1; }
    n=$((n+1))
done
test "$n" -gt 0
echo "Matched four reports, $total changed inputs and $n changed calls."
finished=yes
