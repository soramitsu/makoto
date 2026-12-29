# Stage the compiler's original C declarations and check all layouts in
# the real translation unit before the independent interpreter sees them.
simulation_tools() {
    capture_tools
    branch_tools
    site_tools
    build_capture_tool object_layout OBJECT_LAYOUT
    build_capture_tool simulated_streams SIMULATED_STREAMS
    build_capture_tool table_machine TABLE_MACHINE
    build_capture_tool local_origins LOCAL_ORIGINS
    build_capture_tool lookup_index LOOKUP_INDEX
    build_capture_tool evaluation_index EVALUATION_INDEX
    build_capture_tool assignment_cases ASSIGNMENT_CASES
    build_capture_tool descriptor_paths DESCRIPTOR_PATHS
    types=$here/object_layout/types.tsv
    constants=$here/object_layout/constants.json
}
source_tree() (
    local src=$1 mode=$2 dir=$3 sanitize=0
    set -- "$src/table_cases.c"
    if [[ -f $src/local_output_observe.c ]]; then set -- "$@" "$src/local_output_observe.c"; fi
    "$OBJECT_LAYOUT" assertions "$types" "$@" > "$work/assertions"
    "$ARENA_INPUTS" text "$work/assertions" /1 > "$work/abi"
    (cd "$src"; cc -std=c11 -O2 -Wall -Wextra -Werror -DCAPTURE_PAYLOADS -DCAPTURE_ARENA \
        -DCAPTURE_ARENA_FIELDS -x c -fsyntax-only - < "$work/abi")
    parse_unit "$src" System "$dir" "$mode" 0
    cd "$dir"
    "$OBJECT_LAYOUT" machine "$types" declarations reached "$constants" > stats
    "$ARENA_INPUTS" value "$work/assertions" /0 > checks
    "$ARENA_INPUTS" object layout_assertions checks > extra
    "$TABLE_INPUTS" stats stats extra > coverage
)
simulation_trees() {
    stage_c_units "$work"
    source_tree "$work/raw" plain "$work/before"
    source_tree "$work/observed" observed "$work/after"
    check_pair "$work" System
    "$ARENA_INPUTS" value "$work/report" /2 > "$work/reads"
    "$ARENA_INPUTS" object 'plain observed projection' \
        "$work/before/coverage" "$work/after/coverage" "$work/reads" > "$work/trees"
}

# The live process and the interpreter keep separate addresses, byte
# streams, independent indexes and byte schedules. Only the reply bytes,
# logical counts and ordered primitive/destination pairs cross the boundary.
stream_summary() {
    local files=(arenaLog searchLog replyLog sharedBytes lookupBytes)
    check_guards
    limit_facts
    "$CONDITION_CAPTURE" check-limits limit-inputs limits
    "$CONDITION_CAPTURE" predicates lookupBytes > predicates
    "$ARENA_INPUTS" text predicates /0 > stripped
    "$ARENA_INPUTS" value predicates /1 > positions
    "$CALLER_LOOKUP" parse stripped > sites-lookup
    lookup_facts
    "$CALLER_LOOKUP" check lookup-facts sites-lookup > lookup
    merge_fields record lookup lookup
    "$ARENA_INPUTS" tuple record 'lookup headers' 0 > lookup-inputs
    "$CONDITION_CAPTURE" check-predicates lookup-inputs positions > grouped
    merge_fields record 'predicate predicate_positions' grouped positions
    "$OBSERVER_STREAM" lines lookupBytes > checked-lines
    "$SIMULATED_STREAMS" lines checked-lines > lookup-lines
    "$SIMULATED_STREAMS" lines full > shared
    merge_fields record 'raw_searches lookup_lines shared' search lookup-lines shared
    bash "$here/local_reports.sh" --evaluation --history "$history" --expected > expected-report
    "$ARENA_INPUTS" compact expected-report > plan
    "$SIMULATED_STREAMS" summary plan record > counts

    "$SIMULATED_STREAMS" writes calls-wire > modeled
    "$SUBMISSION_PLAN" check calls-wire "${files[@]}"
    "$ARENA_INPUTS" text modeled /0 > completed
    "$ARENA_INPUTS" text modeled /1 > destinations
    "$ARENA_INPUTS" journal "$rows" record 0 > inputs
    "$OUTPUT_JOURNAL" schedule inputs > expected-tags
    "$OUTPUT_JOURNAL" check completed expected-tags "${files[@]}"
    "$SUBMISSION_TRACE" schedule completed "$rows" "$owners" > byte-order
    "$SUBMISSION_TRACE" destinations destinations byte-order
}
live_streams() (
    cd "$work/raw"
    capture_build System 1
    readback=0 observe_calls System "$length" 1 System
    cd "$work/observed"
    capture_build System 1
    observe_guard System System 1
    cd System
    cmp "$work/raw/System/replyLog" replyLog
    observe_journal System > live-reads
    "$SIMULATED_STREAMS" normalize submissions > calls-wire
    stream_summary
)
modeled_streams() (
    local live=$work/observed/System
    mkdir "$work/model"
    cd "$work/model"
    "$TABLE_MACHINE" "$work"/{before,after}/{tree,types}.json "$constants" "$walk/probes.json" \
        "$work/commands" "$reverse" "$reuse" > "$work/paired"
    cmp "$live/replyLog" replyLog
    "$SIMULATED_STREAMS" compare "$live/calls-wire" operations > "$work/operations"
    mkdir System
    mv arenaLog allocations
    mv replyLog replies
    mv operations System/calls-wire
    mv searchLog sharedBytes lookupBytes System
    decode_observation System "$length" 1 System
    read_search System
    decode_search System
    decode_guard System 1
    cd System
    stream_summary
    cmp counts "$live/counts"
)
simulation_report() (
    cd "$work"
    if (( sanitize )); then printf true; else printf false; fi > sanitized
    # table_machine returns successfully only after its 14 object/stream,
    # five event, four lifetime and three Clang mutation controls pass.
    printf 26 > controls
    "$ARENA_INPUTS" object 'trees live operations sanitized controls paired' \
        trees observed/System/counts operations sanitized controls paired > complete
    "$SIMULATED_STREAMS" report complete
    printf '\n'
)
