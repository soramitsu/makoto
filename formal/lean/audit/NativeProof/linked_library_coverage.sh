#!/usr/bin/env bash
# Verify all three reports against regenerated source and compare full
# statements. Proof modes also check the statements in their own packages.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$here/../../../.." && pwd -P)
usage() {
    cat <<'EOF'
usage: bash linked_library_coverage.sh [--release]
    [--text REPORT --collections REPORT --kvstore REPORT --kamotsu PRODUCER [--report-controls]]
    [--prove-helpers] [--prove-lemmas] [--prove-all [--traces FILE]] [--remaining FILE]

Supply all three proof-coverage reports with their producing executable,
or use a Lean proof mode under lake env. --remaining writes a fresh TSV
of IDs outside the complete audit scope regardless of which proofs ran.
--release selects optimized Rust libraries for the observers.
EOF
}
invalid() { usage >&2; exit 2; }
text= collections= kvstore= compiler= remaining= traces= controls= release=
helpers=0 lemmas=0 all=0
while (( $# )); do
    case $1 in
        --release) release=--release ;;
        --report-controls) controls=--controls ;;
        --prove-helpers) helpers=1 ;;
        --prove-lemmas) lemmas=1 ;;
        --prove-all) all=1; helpers=1; lemmas=1 ;;
        --kamotsu) [[ $# -ge 2 && -x $2 && ! -d $2 ]] || invalid
            compiler=$2; shift ;;
        --text|--collections|--kvstore) [[ $# -ge 2 && -f $2 ]] || invalid
            case $1 in
                --text) text=$2 ;;
                --collections) collections=$2 ;;
                --kvstore) kvstore=$2 ;;
            esac
            shift ;;
        --remaining|--traces) [[ $# -ge 2 && $2 ]] || invalid
            if [[ $1 == --remaining ]]; then remaining=$2; else traces=$2; fi
            shift ;;
        -h|--help) usage; exit 0 ;;
        *) invalid ;;
    esac
    shift
done
[[ ! $traces || ( $all == 1 && $traces != "$remaining" ) ]] || invalid
if [[ $text || $collections || $kvstore || $compiler || $controls ]]; then
    [[ $text && $collections && $kvstore && $compiler ]] || invalid
else
    (( helpers || lemmas )) || invalid
fi
for output in "$remaining" "$traces"; do
    if [[ -e $output || -L $output ]]; then
        echo "Refusing to overwrite $output" >&2
        exit 1
    fi
done

work=$(mktemp -d "${TMPDIR:-/tmp}/linked-library-coverage.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
. "$here/linked_text/library.sh"
library_tools
library_observer $release
if [[ $compiler ]]; then
    if [[ -z ${LINKED_COVERAGE:-} ]]; then
        build_library_tool linked_coverage
        export LINKED_COVERAGE="$work/linked_coverage/target/debug/linked_coverage"
    fi
    if [[ -z ${EVIDENCE_SCHEMA:-} ]]; then
        build_library_tool evidence_schema
        export EVIDENCE_SCHEMA="$work/evidence_schema/target/debug/evidence_schema"
    fi
fi
export LC_ALL=C
observe() {
    local package=$1 report=$2
    mkdir "$work/$package"
    "$work/text-observer" "$work/$package" "$package" "${sources[@]}"
    if [[ $report ]]; then
        bash "$here/linked_coverage/check.sh" "$package" "$work/$package" "$compiler" "$report" $controls
    fi
}
sources=("$root"/std/text/src/*.mkt)
observe makoto_text "$text"
sources+=("$root"/std/collections/src/*.mkt)
observe makoto_collections "$collections"
sources+=("$root"/examples/0.2/kvstore/src/*.mkt)
observe kvstore "$kvstore"
"$LINKED_TEXT" makoto_collections compare "$work/makoto_collections" "$prelude" "$work/makoto_text" \
    > "$work/text.count"
"$LINKED_TEXT" kvstore compare "$work/kvstore" "$prelude" "$work/makoto_collections" > "$work/store.count"
read -r strings standalone < "$work/text.count"
read -r library total < "$work/store.count"
[[ $standalone == "$library" ]]

if [[ $remaining || $all == 1 ]]; then
    "$LINKED_TEXT" makoto_text inventory "$work/makoto_text" > /dev/null
    library_selection kvstore "$work/kvstore" helper
    library_selection kvstore "$work/kvstore" lemma
    library_scope "$work/kvstore" > "$work/scope"
    read -r selected distinct < "$work/scope"
    tail -n +2 "$work/scope" > "$work/rest"
    echo "Lean audit scope includes $selected IDs with $distinct distinct goal digests. $((total-selected)) IDs remain outside it."
    if (( all )) && [[ -s $work/rest ]]; then
        echo 'The linked store has obligations outside the Lean audits.' >&2
        exit 1
    fi
fi

prove() (
    cd "$work"
    export LEAN_PATH="$work:$LEAN_PATH"
    lean -DautoImplicit=false -DwarningAsError=true -Dlinter.unusedVariables=false \
        -DmaxRecDepth=4096 -o "$1.olean" "$1.lean"
    leanchecker "$1"
)
prove_text() {
    local package=$1 module=$2
    "$LINKED_TEXT" "$package" module "$work/$package" "$prelude" "$here" "$work/makoto_text" > "$work/$module.lean"
    prove "$module"
    echo "$module checked $strings string obligations, plus boundary cases."
}
prove_family() {
    local package=$1 module=$2 mode=$3 dir=$work/$1
    library_selection "$package" "$dir" "$mode"
    library_module "$package" "$dir" "$here" "${mode}s" > "$work/$module.lean"
    prove "$module"
    local count
    count=$(wc -l < "$dir/$mode.ids")
    echo "Checked $((count)) original collection $mode obligations in $package."
}
if (( helpers || lemmas )); then
    (
        cd "$work"
        export LEAN_PATH="$work:${LEAN_PATH:?run under lake env}"
        mkdir -p audit/NativeProof
        cp "$here/AxiomCheck.lean" audit/NativeProof/
        lean -DwarningAsError=true -o audit/NativeProof/AxiomCheck.olean audit/NativeProof/AxiomCheck.lean
    )
    if (( all )); then
        cmd=(bash "$here/kvstore_decrease.sh")
        if [[ $release ]]; then cmd+=("$release"); fi
        if [[ $kvstore ]]; then cmd+=(--coverage "$kvstore" --kamotsu "$compiler"); fi
        if [[ $traces ]]; then cmd+=(--traces "$work/traces.json"); fi
        "${cmd[@]}"
        prove_text makoto_text Text
        prove_text kvstore StoreText
    fi
    for package in makoto_collections kvstore; do
        prefix=
        if [[ $package == kvstore ]]; then prefix=Store; fi
        if (( helpers )); then prove_family "$package" "${prefix}Helpers" helper; fi
        if (( lemmas )); then prove_family "$package" "${prefix}Lemmas" lemma; fi
        if (( all )) && [[ $package == makoto_collections ]]; then
            library_module "$package" "$work/$package" "$here" operations > "$work/CollectionOperations.lean"
            prove CollectionOperations
            prove_text "$package" CollectionText
            echo "Lean and leanchecker checked all $library original $package obligation IDs."
        fi
    done
fi
if (( all )); then echo "Lean and leanchecker checked all $total original kvstore obligation IDs."; fi
if [[ $remaining ]]; then (set -C; cat "$work/rest" > "$remaining"); fi
if [[ $traces ]]; then (set -C; cat "$work/traces.json" > "$traces"); fi
echo "Matched all $strings string statements in collections and all $library library statements in kvstore."
