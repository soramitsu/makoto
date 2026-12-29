#!/usr/bin/env bash
# Regenerate the operand classifiers or scalar printer and optionally replay
# each altered Rust input through the unchanged independent Lean proof.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
repo=$(CDPATH='' cd "$here/../../../.." && pwd -P)
data=$here/statement_operands
usage() { echo "usage: $0 [--text] [--write] [--mutations]"; }
mode=rules
write=false
mutations=false
while (( $# )); do
    case "$1" in
        --text) mode=text ;;
        --write) write=true ;;
        --mutations) mutations=true ;;
        -h|--help) usage; exit 0 ;;
        *) usage >&2; exit 2 ;;
    esac
    shift
done
work=$(mktemp -d "${TMPDIR:-/tmp}/statement-operands.XXXXXXXX")
work=$(CDPATH='' cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z ${STATEMENT_OPERANDS:-} ]]; then
    cp -R "$data"/{Kamotsu.toml,src} "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    STATEMENT_OPERANDS=$work/target/debug/statement_operands
elif [[ $STATEMENT_OPERANDS != /* ]]; then
    STATEMENT_OPERANDS=$PWD/$STATEMENT_OPERANDS
fi
cp "$repo/crates/ukehi/src/term.rs" "$work/"
if [[ $mode == text ]]; then
    cp "$repo/crates/ukehi/src/names.rs" "$work/"
    source_module=StatementOperandTextSource
    target=StatementOperandText
else
    source_module=StatementOperandSource
    target=StatementOperandRules
fi
extract() {
    (cd "$work" && "$STATEMENT_OPERANDS" term.rs "$mode" names.rs "$@")
}
extract check > "$work/0.lean"
if "$write"; then
    cp "$work/0.lean" "$here/$source_module.lean"
elif ! cmp -s "$work/0.lean" "$here/$source_module.lean"; then
    echo "$source_module.lean differs from the Rust printer. Regenerate and review." >&2
    exit 1
fi
if "$mutations"; then
    extract mutations "$data/$mode.json" > "$work/report"
    if ! bash "$here/run_mutations.sh" "$work" "$source_module.lean" "$target" \
            "$source_module" "$target" > "$work/log" 2>&1; then
        cat "$work/log" >&2
        exit 1
    fi
    cat "$work/report"
fi
