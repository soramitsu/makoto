#!/usr/bin/env bash
# Compile the reviewed Rust source readers once, then let the unchanged
# Lean modules decide whether each changed model fails at its expected proof.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
root=$(CDPATH='' cd "$here/../../../.." && pwd -P)
action=$1
shift
case $action in
    selector)
        name=selector_dispatch
        crate=kamotsu
        modules=(SelectorDispatchSource SelectorDispatch)
        ;;
    printer)
        name=statement_terms
        crate=ukehi
        modules=(StatementTermSource StatementTermSyntax StatementTerms StatementTermGoal)
        ;;
    syntax)
        name=statement_term_syntax
        crate=kamotsu
        modules=(StatementTermSyntax StatementTerms StatementTermGoal)
        ;;
    *) echo "Unknown source reader $action" >&2; exit 2 ;;
esac
usage() { echo "usage: $name.sh [--write] [--mutations]"; }
mode=plain
write=false
for arg in "$@"; do
    case "$arg" in
        --write) write=true ;;
        --mutations) mode=controls ;;
        -h|--help) usage; exit 0 ;;
        *) usage >&2; exit 2 ;;
    esac
done

work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-$name.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z ${RUST_SOURCES:-} ]]; then
    cp -R "$here/rust_sources"/{Kamotsu.toml,src} "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    RUST_SOURCES=$work/target/debug/rust_sources
fi
cp -R "$root/crates/$crate/src" "$work/crate"
templates=$here/rust_sources/$action
case $action in
    selector) supplemental=$templates/header.lean.in ;;
    printer) supplemental=$templates/state.lean.in ;;
    syntax)
        cp "$root/crates/ukehi/src/term.rs" "$work/"
        supplemental=$work/term.rs
        ;;
esac
"$RUST_SOURCES" "$action" "$mode" "$work/crate" "$templates/rules.json" \
    "$supplemental" "$work" "$templates/controls.json" > "$work/report"
module=${modules[0]}
if ! "$write" && ! cmp -s "$here/$module.lean" "$work/0.lean"; then
    echo "$module differs from the reviewed Rust source. Regenerate and review." >&2
    exit 1
fi
if [[ $mode == controls ]]; then
    if ! bash "$here/run_mutations.sh" "$work" "$module.lean" - \
            "${modules[@]}" > "$work/comparisons" 2>&1; then
        cat "$work/comparisons" >&2
        exit 1
    fi
fi
if "$write"; then cp "$work/0.lean" "$here/$module.lean"; fi
cat "$work/report"
