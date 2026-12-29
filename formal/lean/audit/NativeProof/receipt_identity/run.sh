#!/usr/bin/env bash
# Keep Cargo and Lean invocations outside the verifier. The native reader
# provides only the original terms to Lean, then checks every result.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
formal=$(CDPATH='' cd "$here/../.." && pwd -P)
root=$(CDPATH='' cd "$formal/../.." && pwd -P)
data=$here/receipt_identity
action=$1
shift
usage() {
    case $action in
        receipt) echo 'usage: receipt_identity.sh [--controls] [--package PATH --ofuda FILE] [--harness FILE]' ;;
        syntax) echo 'usage: statement_syntax.sh [--controls] [--package PATH --ofuda FILE] [--harness FILE] [--lean-path DIR]' ;;
        replay) echo 'usage: statement_term_replay.sh [--inventory FILE ...] [--package PATH --ofuda FILE] [--harness FILE] [--lean FILE] [--lean-path DIR]' ;;
    esac
}
invalid() { usage >&2; exit 2; }
controls=false
package=
archive=
harness=
lean=
modules=$formal/.lake/build/lib/lean
inventories=()
while (( $# )); do
    case $1 in
        -h|--help) usage; exit 0 ;;
        --controls) [[ $action != replay ]] || invalid; controls=true; shift; continue ;;
        --*=*) key=${1%%=*}; value=${1#*=} ;;
        --*) (( $# >= 2 )) || invalid; key=$1; shift; value=$1 ;;
        *) invalid ;;
    esac
    [[ -n $value && $value != --* ]] || invalid
    case $value in /*) ;; *) value=$PWD/$value ;; esac
    case $key in
        --package) package=$value ;;
        --ofuda) archive=$value ;;
        --harness) harness=$value ;;
        --lean-path) [[ $action != receipt ]] || invalid; modules=$value ;;
        --lean) [[ $action == replay ]] || invalid; lean=$value ;;
        --inventory) [[ $action == replay ]] || invalid; inventories+=("$value") ;;
        *) invalid ;;
    esac
    shift
done
if [[ -n $package || -n $archive ]]; then
    [[ -n $package && -n $archive ]] || invalid
    package=$(CDPATH='' cd "$package" && pwd -P)
    [[ -f $archive ]] || { echo "No release at $archive" >&2; exit 1; }
    evidence=$archive
    case ${archive##*/} in
        *.*) evidence=${archive%.*} ;;
    esac
    evidence=$evidence.evidence
elif ! "$controls" && (( ${#inventories[@]} == 0 )); then
    invalid
fi
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-statements.XXXXXXXX")
work=$(CDPATH='' cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z ${RECEIPT_IDENTITY:-} ]]; then
    cp -R "$data"/{Kamotsu.toml,src} "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    RECEIPT_IDENTITY=$work/target/debug/receipt_identity
fi
prelude=$formal/Makoto/Prelude.lean
observe() (
    cd "$root"
    export MAKOTO_AUDIT_PACKAGE=$package MAKOTO_AUDIT_TRACE=$work/observer.json
    rm -f "$MAKOTO_AUDIT_TRACE"
    if [[ -n $harness ]]; then
        "$harness" --exact "$1" --ignored
    else
        cargo test --locked --offline -p kamotsu --lib "$1" -- --exact --ignored
    fi
    [[ -s $MAKOTO_AUDIT_TRACE ]] || { echo "Missing observer output for $1" >&2; exit 1; }
)

if [[ $action == receipt ]]; then
    if "$controls"; then
        cp "$data/Frames.lean.in" "$work/Frames.lean"
        (cd "$formal" && lean --root "$work" -DwarningAsError=true --run "$work/Frames.lean") > "$work/frames"
        "$RECEIPT_IDENTITY" controls "$prelude" "$work/frames"
    fi
    if [[ -n $package ]]; then
        observe native_proof::audit::export_identity_inventory
        "$RECEIPT_IDENTITY" receipt "$archive" "$work/observer.json" "$prelude" "$evidence"
    fi
    exit 0
fi

modules=$(CDPATH='' cd "$modules" && pwd -P)
if [[ -z $lean || -n $package || $action == syntax ]]; then
    printer_lean=$(cd "$formal" && lake env which lean)
    if [[ -z $lean ]]; then lean=$printer_lean; fi
fi
cp "$here/StatementRun.lean.in" "$work/Print.lean"
cp "$here/StatementTermRun.lean.in" "$work/TermRun.lean"
render() {
    local executable=$lean
    if [[ $3 == Print ]]; then executable=$printer_lean; fi
    "$RECEIPT_IDENTITY" inputs "$1" "$2" > "$work/input.jsonl"
    if ! (cd "$work" && LEAN_PATH="$modules:$formal/.lake/build/lib/lean" \
        "$executable" -DwarningAsError=true --run "$3.lean" input.jsonl) > "$work/printed.jsonl"; then
        tail -c 1500 "$work/printed.jsonl" >&2
        exit 1
    fi
}
total=0
replay() {
    local count
    render inventory "$1" TermRun
    count=$("$RECEIPT_IDENTITY" compare replay "$1" "$work/printed.jsonl")
    [[ $count =~ ^[0-9]+$ ]] || exit 1
    echo "Reproduced $count released statements with the generated Rust term printer."
    total=$((total+count))
}
if "$controls"; then
    render cases "$data/statements.json" Print
    "$RECEIPT_IDENTITY" compare cases "$data/statements.json" "$work/printed.jsonl"
    observe native_proof::audit::statement_syntax::export_printer_controls
    render rust "$work/observer.json" Print
    "$RECEIPT_IDENTITY" compare rust "$work/observer.json" "$work/printed.jsonl"
fi
if (( ${#inventories[@]} )); then
    for inventory in "${inventories[@]}"; do
        cp "$inventory" "$work/stored.json"
        replay "$work/stored.json"
    done
fi
if [[ -n $package ]]; then
    observe native_proof::audit::export_statement_syntax
    render inventory "$work/observer.json" Print
    "$RECEIPT_IDENTITY" compare audit "$work/observer.json" "$work/printed.jsonl" "$archive" "$prelude" "$evidence"
    if [[ $action == replay ]]; then replay "$work/observer.json"; fi
fi
if [[ $action == replay ]]; then echo "Total $total statements."; fi
