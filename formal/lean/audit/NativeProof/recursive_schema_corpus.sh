#!/usr/bin/env bash
# Regenerate the independent Lean replay from the released definitions.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
usage() {
    echo "usage: $0 --definitions FILE [--label TEXT] [--module NAME] [--no-broken] [--write]"
    echo 'Read a JSON export with a definitions field or a Lean definitions file.'
    echo 'Check the module by default. Use --write to replace it, or --no-broken to omit the six text changes.'
}
definitions=''
label='signed Norito'
module=RecursiveSchemaSigned
mode=controls
write=false
while (( $# )); do
    case "$1" in
        --no-broken) mode=plain ;;
        --write) write=true ;;
        --definitions|--label|--module)
            [[ $# -ge 2 ]] || { usage >&2; exit 2; }
            case "$1" in
                --definitions) definitions=$2 ;;
                --label) label=$2 ;;
                --module) module=$2 ;;
            esac
            shift ;;
        --definitions=*) definitions=${1#*=} ;;
        --label=*) label=${1#*=} ;;
        --module=*) module=${1#*=} ;;
        -h|--help) usage; exit 0 ;;
        *) usage >&2; exit 2 ;;
    esac
    shift
done
[[ -n $definitions && -n $module && $module != */* ]] || { usage >&2; exit 2; }
work=$(mktemp -d "${TMPDIR:-/tmp}/recursive-schema-corpus.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z ${RECURSIVE_SCHEMA_CORPUS:-} ]]; then
    cp -R "$here/recursive_schema_corpus"/{Kamotsu.toml,src} "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    RECURSIVE_SCHEMA_CORPUS=$work/target/debug/recursive_schema_corpus
fi
case "$definitions" in
    *.json) kind=json ;;
    *) kind=lean ;;
esac
"$RECURSIVE_SCHEMA_CORPUS" "$definitions" "$kind" "$label" "$module" "$mode" \
    "$work/expected.lean" > "$work/report"
if "$write"; then
    cp "$work/expected.lean" "$here/$module.lean"
elif ! cmp -s "$here/$module.lean" "$work/expected.lean"; then
    echo "$module.lean differs from the released declarations" >&2
    exit 1
fi
cat "$work/report"
