#!/bin/sh
# Check the reader of labeled tables against recorded answers.
#   table_check.sh COMPILER
# recorded/table.txt has the answers of kamotsu at revision 48cecfbf to
# `learn --examples FILE --architecture table`, and to
# `learn --evaluate --inputs FILE` for texts that are no JSON (`fault`). At
# that revision `--examples` has no words of its own for a table that it
# cannot read, so `refused` records only that. The words are in the tests.
set -eu
if [ "$#" != 1 ]; then echo "usage: table_check.sh COMPILER" >&2; exit 2; fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-table.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C
sh "$here/table_build.sh" "$1" "$tmp/table" "$tmp/tests"
"$tmp/tests"
count=0
failed=0
finish() {
    [ -n "$status" ] || return 0
    count=$((count+1))
    code=0
    "$tmp/table" "$tmp/in" > "$tmp/out" 2> "$tmp/err" || code=$?
    if [ "$words" = refused ]; then
        if grep -q '^says: --examples: ' "$tmp/out"; then cp "$tmp/out" "$tmp/want"; fi
    fi
    if [ "$code" != "$status" ] || [ -s "$tmp/err" ] || ! cmp -s "$tmp/want" "$tmp/out"; then
        failed=$((failed+1))
        echo "different answer (exit $code) for: $(head -c 200 "$tmp/in")"
        head -c 1000 "$tmp/want"
        head -c 1000 "$tmp/out"
    fi
    status=
}
status=
words=
# The escapes of printf %b keep every byte of a text in one line.
while IFS= read -r line; do
    text=${line#*: }
    case "$line" in
        'json: '*) finish; printf '%b' "$text" > "$tmp/in"; : > "$tmp/want"; words= ;;
        'fault: '*) status=1; printf 'says: invalid --examples JSON: %b\n' "$text" > "$tmp/want" ;;
        'says: '*) status=1; printf 'says: %b\n' "$text" > "$tmp/want" ;;
        'refused: '*) status=1; words=refused ;;
        'types: '*|'file: '*|'rows: '*) status=0; printf '%s\n' "$line" >> "$tmp/want" ;;
        '') ;;
        *) echo "unknown line $line" >&2; exit 1 ;;
    esac
done < "$here/recorded/table.txt"
finish
if [ "$failed" != 0 ]; then echo "$failed of $count tables have a different answer" >&2; exit 1; fi
echo "Labeled tables: $count recorded answers passed"
