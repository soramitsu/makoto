# Live C checks and the source-only rebuild of their import closure.
# Source in a disposable work directory with $history and $here set.
direct_tools() {
    build_capture_tool direct_controls DIRECT_CONTROLS
    direct_rules=$here/direct_controls
    direct_cc=(cc -std=c11 -O2 -Wall -Wextra -Werror -DCAPTURE_PAYLOADS
        -DCAPTURE_ARENA -DCAPTURE_ARENA_FIELDS -fsyntax-only)
    strict=(lean -DwarningAsError=true -DautoImplicit=false -Dlinter.unusedVariables=false -DmaxRecDepth=4096)
}
direct_sources() (
    local readback=1 stage=--stage-local
    capture_tools
    journal_tools
    mkdir "$1"
    stage_c_units "$1"
    mv "$1/raw" "$1/plain"
    for src in plain observed; do
        (cd "$1/$src"; "${direct_cc[@]}" table_cases.c)
    done
    mkdir "$1/layouts"
)
check_lean_module() (
    local name=$1 file=${1//.//}
    if [[ $name == Makoto.* ]]; then
        lean -DwarningAsError=true -o "$file.olean" "$file.lean"
    else
        "${strict[@]}" -o "$file.olean" "$file.lean"
    fi
    leanchecker "$name"
)
stage_lean_module() {
    if [[ $# == 3 ]]; then
        "$DIRECT_CONTROLS" declarations "$3" "$2" > "$1.lean"
    else
        "$DIRECT_CONTROLS" module "$2" > "$1.lean"
    fi
    check_lean_module "$1"
}
wait_for_modules() {
    local child failed=0
    for child in "${children[@]}"; do
        wait "$child" || failed=1
    done
    children=()
    if (( failed )); then exit 1; fi
}
rebuild_direct() (
    local layer name previous= count=0 children=()
    cd "$work/imports"
    "$DIRECT_CONTROLS" stage-imports "$here/capture_proofs/direct.txt" "$here" "$history" \
        "$here/../.." > plan
    # Each line names a module staged from source. Wait at dependency
    # boundaries so Lean never imports a partially built .olean.
    while IFS=$'\t' read -r layer name; do
        if (( ${#children[@]} )) && [[ $layer != "$previous" || ${#children[@]} -ge $jobs ]]; then
            wait_for_modules
        fi
        (
            check_lean_module "$name"
            echo "Checked $name"
        ) </dev/null &
        children+=("$!")
        previous=$layer
        count=$((count+1))
    done < plan
    (( count > 0 )) || exit 1
    wait_for_modules
    echo "Rebuilt $count modules from source."
)
verdict() {
    if ! "$DIRECT_CONTROLS" "$@"; then
        head -c 600 "$3" >&2
        exit 1
    fi
}
layout_control() {
    local rc=0
    "$DIRECT_CONTROLS" layout layouts/table_cases.c > altered
    "${direct_cc[@]}" -Iobserved -x c - < altered > diagnostic 2>&1 || rc=$?
    printf '%d' "$rc" > outcome
    verdict assert outcome diagnostic
    echo "Rejected swapped Block size and ID at the registry field assertion."
}
source_controls() (
    local rc=0
    mkdir "$work/framing"
    cd "$work/framing"
    export LEAN_PATH="$PWD:$LEAN_PATH"
    "$DIRECT_CONTROLS" stage-cases
    "${strict[@]}" Invalid.lean > diagnostic 2> errors || rc=$?
    printf '%d' "$rc" > outcome
    verdict framing outcome diagnostic
    stage_lean_module Lines "$direct_rules/Lines.lean.inc"
    echo "Rejected five malformed C inputs and preserved whitespace across line 64."
)
direct_mutations() (
    local original=$PWD id path module theorem refresh replacement rc
    mkdir "$work/edits"
    cd "$work/edits"
    "$DIRECT_CONTROLS" stage-changes "$direct_rules/edits.jsonl" "$original" > edits
    while IFS=$'\t' read -r id path module theorem refresh replacement; do
        mkdir variant
        (
            cd variant
            cp -R "$original/plain" "$original/observed" .
            cp "../$id" "$path"
            (cd "${path%/*}"; "${direct_cc[@]}" table_cases.c)
            export LEAN_PATH="$PWD:$LEAN_PATH"
            if (( refresh )); then
                stage_lean_module LocalCDirect "$here/LocalCDirect.lean.inc"
            fi
            cp "$original/$module.lean" .
            rc=0
            "${strict[@]}" "$module.lean" > diagnostic 2>&1 || rc=$?
            printf '[%d,"%s","%s"]' "$rc" "$module" "$theorem" > outcome
            verdict mismatch outcome diagnostic "$module.lean"
            echo "Rejected $path $replacement at $theorem"
        ) </dev/null
        rm -r variant
    done < edits
)
check_direct() (
    local controls=$1 name
    direct_sources "$work/c"
    cd "$work/c"
    export LEAN_PATH="$PWD:$LEAN_PATH"
    "$DIRECT_CONTROLS" live "$direct_rules/live.txt" > live
    while read -r name; do
        stage_lean_module "$name" "$here/$name.lean.inc" </dev/null
        echo "$name passed Lean and leanchecker."
    done < live
    "${direct_cc[@]}" -Iobserved layouts/table_cases.c
    echo "Checked 42 sample types and sizes, lookup offsets, and input and allocation layouts."
    if (( controls )); then
        layout_control
        source_controls
        direct_mutations
    fi
)
