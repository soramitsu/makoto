# All independent predictions come from the native readers. Keep the
# observed streams separate until each reader has replayed its inputs.
capture_history() (
    stage_samples "$work/headers"
    cd "$work/headers"
    run_history
)
both_builds() (
    local base=$work
    for sanitize in 0 1; do
        work=$base/build-$1-$sanitize
        compiler='ordinary C'
        if (( sanitize )); then compiler='ASan and UBSan'; fi
        mkdir "$work"
        cp "$base"/{original.c,steps} "$work/"
        "$@"
    done
)
guard_variant() (
    stage_samples "$work/swapped"
    cd "$work/swapped"
    guarded_sources
    cp guarded.c process.c
    cp guarded_caller.c table_cases.c
    fresh_arena
    capture_build Fresh 1
    observe_guard Fresh original 0
    (cd original; check_guards)
    "$BRANCH_VARIANTS" guarded guarded.c > process.c
    capture_build Fresh 1
    observe_guard Fresh changed 0
    cd changed
    cmp marks ../original/marks
    cmp markers ../original/markers
    "$ARENA_INPUTS" errors "$owners" > errors
    replay_variant guards decisions 'guard path' ../original/decisions errors
    echo "Both fresh-slot runs passed the 35-call byte and address checks with $compiler. Only site 5 differed. Rejected all 10 changed appends and 5 changed refusals."
)
caller_controls() {
    local rejected layout
    if (( !sanitize )); then
        rejected=$("$CALLER_LOOKUP" source-edits "$here/table_cases.c" "$lookup_rules/prelude.c.inc" "$lookup_rules/edits.jsonl")
        echo "Rejected $rejected changes in the direct caller's lookup source."
    fi
    capture_history
    for layout in System Reuse Fresh; do
        [[ $(cat "$work/headers/$layout/lookup-rejections") == 29 ]] || exit 1
    done
    echo "Checked 35 caller lookups, 46 hash steps, 56 candidates and 38 memcmp calls per layout with $compiler. Rejected 29 changed lookup logs per layout."
}
predicate_controls() {
    local layout
    capture_history
    for layout in System Reuse Fresh; do
        [[ $(cat "$work/headers/$layout/predicate-rejections") == 154 ]] || exit 1
    done
    echo "Checked 56 length tests, 40 empty-key tests and 38 comparison results per layout with $compiler. Rejected 154 altered observations per layout."
    predicate_variant
}
live_capture() (
    mkdir "$work/live"
    cd "$work/live"
    cp "$target/observe" observe
    if [[ $action == --live-observed ]]; then
        observe_guard System live 1
        (cd live; observe_journal System; check_guards)
        cp output.lines submissions.bin "$target/"
        cp live/searchLog "$target/plain.search"
        cp live/sharedBytes "$target/transfer.log"
        cp live/lookupBytes "$target/lookup.log"
    else
        observe_calls System "$length" 1 live
    fi
    cp live/replyLog "$target/reply"
)
order_controls() (
    local streams=(arenaLog searchLog replyLog sharedBytes lookupBytes)
    local rc layout n
    stage_samples "$work/order"
    cd "$work/order"
    install_journal
    if (( readback )); then
        "$SUBMISSION_TRACE" caller table_cases.c > altered
    else
        "$OUTPUT_JOURNAL" process process.c > altered
        mv altered process.c
        "$OUTPUT_JOURNAL" caller table_cases.c > altered
    fi
    mv altered table_cases.c
    capture_build System 1
    observe_guard System changed 1
    cd changed
    check_guards
    if (( readback )); then
        readback=0 observe_journal System
        cp ../submissions.bin submissions
        "$SUBMISSION_TRACE" check submissions "${streams[@]}" journal > details
        "$SUBMISSION_PLAN" check submissions "${streams[@]}"
        "$SUBMISSION_TRACE" schedule journal "$rows" "$owners" > schedule
        rc=0
        "$SUBMISSION_TRACE" order submissions schedule > out 2> err || rc=$?
        [[ $rc == 1 && ! -s out && $(cat err) == 'wrong submission order' ]] || exit 1
        echo "Rejected 35 delayed input prefixes with matching readbacks, files and LF schedule."
    else
        "$ARENA_INPUTS" journal "$rows" record 0 > journal-inputs
        "$OUTPUT_JOURNAL" reorder journal-inputs ../output.lines "${streams[@]}"
        echo "All five projections matched with $compiler. Rejected 35 early search markers and 35 early owner records in the changed C execution."
    fi
    if (( !swaps )); then return 0; fi
    capture_history
    for layout in System Reuse Fresh; do
        cd "$work/headers/$layout"
        if (( readback )); then
            n=$("$SUBMISSION_PLAN" controls submissions "${streams[@]}")
            echo "$layout rejected $n changes to primitives and call boundaries."
            "$SUBMISSION_TRACE" crossings submissions schedule
            echo "$layout rejected 1177 cross-file swaps including 121 within unfinished lines."
        else
            printf '%s ' "$layout"
            "$OUTPUT_JOURNAL" crossings journal-inputs journal "${streams[@]}"
        fi
    done
)
stage_descriptors() {
    build_capture_tool assignment_cases ASSIGNMENT_CASES
    build_capture_tool descriptor_paths DESCRIPTOR_PATHS
    edits=$here/assignment_cases/edits.tsv
    stage_samples "$work/paths"
    cd "$work/paths"
    "$DESCRIPTOR_PATHS" project local.c caller.c > projections
    "$ARENA_INPUTS" value projections /2 > orders
    "$GUARD_TRACE" labels "$guard_sites" > labels
}
guard_index() {
    "$ARENA_INPUTS" array "$#" "$@" > captured
    "$ARENA_INPUTS" array 3 orders labels captured > evidence
    "$ASSIGNMENT_CASES" index "$rows" "$owners" evidence
}
stage_reports() (
    stage_descriptors
    "$ARENA_INPUTS" compact "$history/arena.json" > portable
    "$ARENA_REPLAY" portable "$rows" "$owners" portable >/dev/null
    local choices=$target/selections
    "$DESCRIPTOR_SAMPLES" routes "$rows" "$owners" "$choices" > routes
    "$TRANSFER_EVENTS" selections "$rows" "$owners" "$choices" > moves
    "$HEADER_EVENTS" plans "$rows" "$owners" portable "$choices" > stores
    "$ARENA_INPUTS" plans "$choices" routes moves stores > plans
    "$ARENA_INPUTS" value projections /0 > paths
    "$ARENA_INPUTS" sites "$sample_sites" > sites
    cp paths sites plans "$target/"
    if (( guards )); then guard_index > "$target/guards.tsv"; fi
)
check_report() {
    local layout
    capture_history
    for layout in System Reuse Fresh; do
        "$ARENA_INPUTS" report "$target" "$work/headers/$layout/record"
    done
    if [[ -s "$timeline" ]]; then
        echo "Matched all lookup and shared markers in all three layouts."
    else
        echo "Matched all three live layouts."
    fi
}
check_index() {
    capture_history
    guard_index "$work/headers/"{System,Reuse,Fresh}/interleave > received
    cmp expected received
}
observe_copies() (
    local i batch n
    "$ASSIGNMENT_CASES" commands "$edits" "$rows" "$work/commands" > commands
    "$ASSIGNMENT_CASES" instrument "$edits" local.c > process.c
    "$ASSIGNMENT_CASES" harness caller.c > table_cases.c
    fresh_arena
    n=$(wc -l < commands)
    [[ $n -eq 7*length ]] || exit 1
    for sanitize in 0 1; do
        compiler='ordinary C'
        if (( sanitize )); then compiler='ASan and UBSan'; fi
        capture_build Fresh 1
        for ((i=0; i<n; i+=length)); do
            batch=copy-$sanitize-$i
            sed -n "$((i+1)),$((i+length))p" commands > "$work/steps"
            observe_search Fresh "$batch"
            decode_search "$batch"
            (
                cd "$batch"
                "$OBSERVER_STREAM" lines ../transfer.log > lines
                split_samples lines
                decode_headers
                check_headers
                sample_projection
                "$DESCRIPTOR_SAMPLES" verify "$rows" "$owners" samples
            )
        done
        echo "All 7 equal-root variants passed the 35-call observations with $compiler. Reached 58 changed statements in fresh slots."
    done
)
assignment_controls() (
    stage_descriptors
    "$ASSIGNMENT_CASES" sources "$edits" local.c caller.c > sources
    "$BRANCH_VARIANTS" guard local.c > guard
    "$DESCRIPTOR_PATHS" variants local.c caller.c sources guard > variants
    "$ASSIGNMENT_CASES" check "$edits" variants > checked
    "$ARENA_INPUTS" value checked /0 > paths
    "$ARENA_INPUTS" value checked /1 > trees
    local n
    if [[ $action == --assignments ]]; then
        n=$("$ARENA_INPUTS" count paths)
        echo "Detected $n changed paths from 12 C edits, including 7 with unchanged roots."
        echo "Rejected swapped field types, an expired local and a mistyped destructor operand."
        if (( observe )); then observe_copies; fi
    else
        n=$("$ARENA_INPUTS" count trees)
        echo "Rejected 10 malformed scalar projections."
        echo "Found $n changed control trees with identical descriptor paths."
        guard_index > expected
        if [[ $file == --write ]]; then (set -C; cat expected > "$index"); fi
        if [[ $file == --check ]]; then cmp "$index" expected; fi
        if (( observe )); then
            both_builds check_index
            both_builds guard_variant
            echo "Matched the guard index to all six executions."
        fi
    fi
)
