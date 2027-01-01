#!/usr/bin/env bash
# The linked audit provides the interpreter observer of production/ and a
# prepared Lean path.
# Makoto orders the proofs, checks the coverage and builds their sources.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
usage() {
    echo "usage: $0 --history DIR --observer PATH [--sanitize]" >&2
    exit 2
}
[[ $# -ge 4 && $# -le 5 && $1 == --history && -d $2 && $3 == --observer && -x $4 ]] || usage
history=$(cd "$2" && pwd -P)
observer=$4
if [[ $# == 5 && $5 != --sanitize ]]; then usage; fi
shift 4
work=$(mktemp -d "${TMPDIR:-/tmp}/retry-execution.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
build_tool() {
    local name=$1
    mkdir "$work/$name"
    cp -R "$here/$name/Kamotsu.toml" "$here/$name/src" "$work/$name/"
    "${KAMOTSU:-kamotsu}" --package "$work/$name" build >&2
}
if [[ -z ${TABLE_PROJECTION:-} ]]; then
    build_tool table_projection
    export TABLE_PROJECTION="$work/table_projection/target/debug/table_projection"
fi
if [[ -z ${RETRY_LEDGER:-} ]]; then
    build_tool retry_ledger
    export RETRY_LEDGER="$work/retry_ledger/target/debug/retry_ledger"
fi
project() { bash "$here/table_projection/check.sh" --core "$history/core.json" "$@"; }
ledger() { bash "$here/retry_ledger/check.sh" --history "$history" "$@"; }
check_module() {
    local module=$1
    "$RETRY_LEDGER" lean-source "$2" > "$work/source"
    cp "$work/source" "$history/$module.lean"
    (
        cd "$history"
        lean -DautoImplicit=false -DwarningAsError=true -Dlinter.unusedVariables=false \
             -DmaxRecDepth=4096 -o "$module.olean" "$module.lean"
        leanchecker "$module"
    )
}
"$RETRY_LEDGER" schedule > "$work/actions"
complete=0
while IFS='|' read -r action name notice <&3; do
    case "$action" in
        coverage)
            if [[ $name == table ]]; then project > "$work/report"
            else project "--$name" > "$work/report"
            fi
            "$RETRY_LEDGER" coverage "$name" "$work/report" ;;
        observe)
            "$observer" retries "$history/core.json" > "$work/retries"
            "$observer" retries "$history/core.json" --clean > "$work/clean"
            cp "$work/retries" "$history/retries.json"
            cp "$work/clean" "$history/clean.json" ;;
        compare) ledger "$@" ;;
        static) check_module "$name" "$here/$name.lean.inc" ;;
        project)
            project --module "$name" > "$work/body"
            check_module "$name" "$work/body" ;;
        ledger)
            ledger --module "$name" > "$work/body"
            check_module "$name" "$work/body" ;;
        done) complete=1 ;;
        *) exit 1 ;;
    esac
    if [[ -n "$notice" ]]; then printf '%s\n' "$notice"; fi
done 3< "$work/actions"
test "$complete" = 1
