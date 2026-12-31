#!/bin/sh
# Check the independent wire models with Lean 4.30.0 and leanchecker.
#   sh wire_models.sh [--controls]
# wire_models.tsv lists the theorems of each model. Each must rest on Lean's
# standard axioms only. With --controls every listed edit of a definition
# must also break its own theorem. BIN selects the Makoto tools.
set -eu
controls=0
case $#:${1-} in
    0:) ;;
    1:--controls) controls=1 ;;
    *) echo "usage: $0 [--controls]" >&2; exit 2 ;;
esac
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-wire.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
sh "$here/build.sh" wire_models - "$work/wire_models"
cd "$work"
LEAN_PATH=$work
export LEAN_PATH
tab=$(printf '\t')
fail() {
    echo "$1" >&2
    cat report >&2
    exit 1
}
grep '^theorems' "$here/wire_models.tsv" > models
while IFS=$tab read -r _ module names; do
    cp "$here/$module.lean" .
    lean -DwarningAsError=true -o "$module.olean" "$module.lean" > report 2>&1 < /dev/null ||
        fail "$module does not check"
    leanchecker "$module" < /dev/null
    {
        echo "import $module"
        for name in $names; do echo "#print axioms $module.$name"; done
    } > queries
    lean -DwarningAsError=true --stdin < queries > report 2>&1 || fail "Unreadable theorems in $module"
    # shellcheck disable=SC2086
    ./wire_models axioms report "$module" $names || fail "Review $module"
    cat report
done < models
[ "$controls" = 1 ] || exit 0
grep '^edit' "$here/wire_models.tsv" > edits
while IFS=$tab read -r _ module theorem before after; do
    # A line feed inside a fragment is spelled \n in the table.
    ./wire_models edit "$module.lean" "$(printf '%b' "$before")" "$(printf '%b' "$after")" > Altered.lean
    status=0
    lean -DwarningAsError=true Altered.lean > report 2>&1 < /dev/null || status=$?
    if [ "$status" != 1 ] || ! ./wire_models rejected report Altered.lean "$theorem"; then
        fail "Expected rejection within $module.$theorem"
    fi
    printf "'%s' changed to '%s' broke %s.%s\n" "$before" "$after" "$module" "$theorem"
done < edits
