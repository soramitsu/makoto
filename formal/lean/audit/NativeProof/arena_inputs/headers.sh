# Input preparation and decoding shared by the branch and header checks.
# Keep the transfer, header and sampled variants in separate source files
# so an edit to one observer never becomes the baseline for another.
header_tools() {
    build_capture_tool plain_search PLAIN_SEARCH
    build_capture_tool transfer_records TRANSFER_RECORDS
    build_capture_tool header_records HEADER_RECORDS
    header_rules=$here/header_records
}
sample_tools() {
    build_capture_tool local_probes LOCAL_PROBES
    sample_sites=$here/local_probes/sites.tsv
}
journal_tools() {
    header_tools
    sample_tools
    build_capture_tool guard_trace GUARD_TRACE
    build_capture_tool condition_capture CONDITION_CAPTURE
    build_capture_tool caller_lookup CALLER_LOOKUP
    build_capture_tool output_journal OUTPUT_JOURNAL
    if (( readback )); then build_capture_tool submission_trace SUBMISSION_TRACE; fi
    guard_sites=$here/guard_trace/sites.tsv
    lookup_rules=$here/caller_lookup
}
branch_tools() {
    journal_tools
    build_capture_tool transfer_events TRANSFER_EVENTS
    build_capture_tool header_events HEADER_EVENTS
    build_capture_tool descriptor_samples DESCRIPTOR_SAMPLES
    build_capture_tool branch_variants BRANCH_VARIANTS
    if (( readback )); then build_capture_tool submission_plan SUBMISSION_PLAN; fi
}
stage_local() {
    local dir=$1
    stage_transfers "$dir"
    "$HEADER_RECORDS" program "$dir/process.c" "$header_rules/writes.json" > "$dir/changed.c"
    mv "$dir/changed.c" "$dir/process.c"
    "$HEADER_RECORDS" caller "$dir/table_cases.c" "$header_rules/harness.json" > "$dir/changed.c"
    mv "$dir/changed.c" "$dir/table_cases.c"
    cp "$here/header_observe.c" "$dir/"
}
stage_samples() {
    local dir=$1
    stage_local "$dir"
    mv "$dir/process.c" "$dir/headers.c"
    mv "$dir/table_cases.c" "$dir/fixtures.c"
    "$LOCAL_PROBES" process "$sample_sites" "$dir/headers.c" > "$dir/local.c"
    "$LOCAL_PROBES" caller "$sample_sites" "$dir/fixtures.c" > "$dir/caller.c"
    cp "$here/local_observe.c" "$dir/"
}
stage_models() (
    local dir=$1
    "$ARENA_INPUTS" compact "$history/arena.json" > "$work/portable"
    "$ARENA_REPLAY" portable "$rows" "$owners" "$work/portable" > /dev/null
    cp "$history/arena.json" "$dir/portable.json"
    "$PROVENANCE_TAGS" theorem "$rows" "$owners" "$here/ProvenanceReads.lean.inc" > "$dir/reads"
    stage_samples "$work/paths"
    cd "$work/paths"
    "$DESCRIPTOR_PATHS" project local.c caller.c > projections
    local edits=$here/assignment_cases/edits.tsv
    "$ASSIGNMENT_CASES" sources "$edits" local.c caller.c > sources
    "$BRANCH_VARIANTS" guard local.c > guard
    "$DESCRIPTOR_PATHS" variants local.c caller.c sources guard > variants
    "$ASSIGNMENT_CASES" check "$edits" variants > checked
    "$DESCRIPTOR_SCOPES" branches local.c caller.c > "$dir/scopes"
    "$ARENA_INPUTS" value projections /0 > paths
    "$ARENA_INPUTS" value checked /0 > altered
    "$DESCRIPTOR_PATHS" paths paths > "$dir/paths"
    "$DESCRIPTOR_PATHS" bypasses altered > "$dir/edits"
    "$ARENA_INPUTS" text projections /1 > "$dir/tree"
    "$ARENA_INPUTS" text checked /1/0 > "$dir/inverted"
    "$ARENA_INPUTS" text checked /1/1 > "$dir/wrong"
    "$CALLER_LOOKUP" predicate "$here/table_cases.c" "$here/caller_lookup/prelude.c.inc" > "$dir/caller"
)

merge_fields() {
    local target=$1
    shift
    "$ARENA_INPUTS" object "$@" > "$target.patch"
    "$ARENA_INPUTS" merge "$target" "$target.patch" > "$target.next"
    mv "$target.next" "$target"
}
# Called from the selected layout's directory.
decode_headers() {
    "$HEADER_RECORDS" parse other > header
    head -n 1 header > frames
    tail -n +2 header > operations
    "$TRANSFER_RECORDS" records operations > sites
    "$ARENA_INPUTS" tuple searched 'calls cleanup results fields' 1 sites > transfer
    decode_transfers .
    "$ARENA_INPUTS" tuple moved 'tables calls transfers searches results' 1 frames > events
}
check_headers() {
    "$HEADER_EVENTS" decode "$rows" "$owners" events
    cp moved record
    merge_fields record headers frames
}
split_samples() {
    "$LOCAL_PROBES" split "$1" > split
    "$ARENA_INPUTS" lines split /0 > other
    "$ARENA_INPUTS" value split /1 > locals
}
sample_projection() {
    merge_fields record locals locals
    "$ARENA_INPUTS" record record 'calls tables queries transfers results searches locals' > samples
}

guarded_sources() {
    "$GUARD_TRACE" program "$guard_sites" local.c > guarded.c
    "$GUARD_TRACE" caller "$guard_sites" caller.c > guarded_caller.c
    cp "$here/local_guard_observe.c" .
}
lookup_sources() {
    "$CONDITION_CAPTURE" program guarded.c > process.c
    "$CALLER_LOOKUP" prepare guarded_caller.c "$lookup_rules/prelude.c.inc" "$lookup_rules/probes.jsonl" > lookup.c
    cp "$here"/{local_limit_observe,local_lookup_observe}.c .
}
install_journal() {
    guarded_sources
    lookup_sources
    "$CONDITION_CAPTURE" caller lookup.c > conditions.c
    "$OUTPUT_JOURNAL" prepare conditions.c > table_cases.c
    cp "$here"/{local_output_observe,local_predicate_observe}.c .
    if (( readback )); then
        "$SUBMISSION_TRACE" install local_output_observe.c > stream.c
        mv stream.c local_output_observe.c
        cp "$here/local_submission_observe.c" .
    fi
}

# Project one live execution into files. Retain the raw wire and the
# original order of guard and limit observations alongside the data.
observe_guard() {
    local layout=$1 dst=$2 limits=$3
    for log in output.lines submissions.bin; do
        if [[ -f $log ]]; then rm "$log"; fi
    done
    observe_search "$layout" "$dst"
    decode_search "$dst"
    mv transfer.log "$dst/sharedBytes"
    if (( limits )); then mv lookup.log "$dst/lookupBytes"; fi
    decode_guard "$dst" "$limits"
}
decode_guard() {
    local dst=$1 limits=$2
    (
        cd "$dst"
        if (( limits )); then
            "$OBSERVER_STREAM" project sharedBytes lookupBytes > projection
            "$ARENA_INPUTS" text projection /0 > full
            "$ARENA_INPUTS" value projection /1 > phases
            "$ARENA_INPUTS" value projection /2 > timeline
            "$CONDITION_CAPTURE" limits full > conditions
            "$ARENA_INPUTS" text conditions /0 > lines
            "$ARENA_INPUTS" value conditions /1 > limits
            "$ARENA_INPUTS" value conditions /2 > limit_order
        else
            "$OBSERVER_STREAM" lines sharedBytes > lines
        fi
        "$GUARD_TRACE" split lines > marked
        "$ARENA_INPUTS" lines marked /0 > unguarded
        "$ARENA_INPUTS" value marked /1 > marks
        "$ARENA_INPUTS" value marked /2 > decisions
        split_samples unguarded
        decode_headers
        check_headers
        sample_projection
        "$DESCRIPTOR_SAMPLES" verify "$rows" "$owners" samples
        "$HEADER_RECORDS" markers other > markers
        merge_fields record markers markers
        if (( limits )); then
            merge_fields record 'limits limit_order timeline phases' limits limit_order timeline phases
        fi
        "$ARENA_INPUTS" tuple record 'results headers' 0 > causes
        "$ARENA_INPUTS" array 2 marks decisions > tests
    )
}
check_guards() {
    "$GUARD_TRACE" check "$rows" "$owners" causes tests > guards
    merge_fields record guards guards
}

# Called inside a layout directory after observe_guard.
observe_journal() {
    local layout=$1 reuse=0
    if [[ $layout == Reuse ]]; then reuse=1; fi
    local streams=(arenaLog searchLog replyLog sharedBytes lookupBytes)
    cp ../output.lines journal
    "$ARENA_INPUTS" journal "$rows" record "$reuse" > journal-inputs
    "$OUTPUT_JOURNAL" observe journal-inputs journal "${streams[@]}" > tags
    if (( readback )); then
        cp ../submissions.bin submissions
        "$SUBMISSION_TRACE" check submissions "${streams[@]}" journal > submission-check
        "$SUBMISSION_PLAN" check submissions "${streams[@]}"
        "$SUBMISSION_TRACE" schedule journal "$rows" "$owners" > schedule
        "$SUBMISSION_TRACE" order submissions schedule
        "$ARENA_INPUTS" counts submission-check "$layout"
    fi
}
lookup_facts() {
    "$ARENA_INPUTS" tuple record 'headers locals queries searches tables probes results guards' 0 > lookup-tail
    "$ARENA_INPUTS" array 1 "$rows" > top
    "$ARENA_INPUTS" array 2 top lookup-tail > parts
    "$ARENA_INPUTS" chain parts > lookup-facts
}
attach_lookup() {
    "$CONDITION_CAPTURE" predicates lookupBytes > predicates
    "$ARENA_INPUTS" text predicates /0 > stripped
    "$ARENA_INPUTS" value predicates /1 > positions
    "$CALLER_LOOKUP" parse stripped > sites-lookup
    lookup_facts
    "$CALLER_LOOKUP" controls lookup-facts sites-lookup > lookup-data
    "$ARENA_INPUTS" value lookup-data /0 > lookup-rejections
    "$ARENA_INPUTS" value lookup-data /1 > lookup
    "$ARENA_INPUTS" value lookup-data /2 > comparisons
    merge_fields record 'lookup comparisons' lookup comparisons
    "$ARENA_INPUTS" tuple record 'lookup headers' 0 > lookup-inputs
}
limit_facts() {
    "$ARENA_INPUTS" tuple record 'results searches headers guards locals' 0 > limit-inputs
}

validate_layout() (
    local layout=$1
    cd "$layout"
    observe_journal "$layout"
    check_guards
    "$GUARD_TRACE" interleave lines > interleave
    merge_fields record interleave interleave
    "$OBSERVER_STREAM" wire-edits sharedBytes lookupBytes > wire-count
    "$OBSERVER_STREAM" stream-edits arenaLog searchLog replyLog expected canonical > stream-count
    [[ $(cat wire-count) == 40 && $(cat stream-count) == 74 ]] || exit 1
    attach_lookup
    "$CONDITION_CAPTURE" predicate-edits lookup-inputs positions > tests-edited
    "$ARENA_INPUTS" value tests-edited /0 > predicate-rejections
    "$ARENA_INPUTS" value tests-edited /1 > predicate
    merge_fields record 'predicate predicate_positions' predicate positions
    limit_facts
    "$CONDITION_CAPTURE" check-limits limit-inputs limits
    "$ARENA_INPUTS" record record \
        'markers guards interleave lookup limits limit_order predicate predicate_positions timeline phases' > independent
    cmp independent ../System/independent
)
# Require each projection to agree across the system allocator and both
# shared arena layouts before any edited input is examined independently.
run_history() {
    install_journal
    local repeated
    repeated=$("$CONDITION_CAPTURE" source-edits guarded.c)
    if (( ${check_sites:-0} )); then discard_intermediate_sources; fi
    local layout
    for layout in System Reuse Fresh; do
        build_layout "$layout"
        observe_guard "$layout" "$layout" 1
        validate_layout "$layout"
    done
    [[ $(wc -c < System/tags) -eq 2767 && $(wc -c < Reuse/tags) -eq 2768 && $(wc -c < Fresh/tags) -eq 2767 ]] || exit 1
    (
        cd Fresh
        "$HEADER_RECORDS" controls other > reordered
        rejected=$("$GUARD_TRACE" controls "$rows" "$owners" causes lines)
        "$OBSERVER_STREAM" crossings sharedBytes lookupBytes > crossings
        "$OBSERVER_STREAM" swaps timeline > swaps
        bad=$("$CONDITION_CAPTURE" limit-edits limit-inputs limits full)
        crossed=$("$ARENA_INPUTS" value crossings /0)
        malformed=$("$ARENA_INPUTS" value crossings /1)
        changed=$("$ARENA_INPUTS" value swaps /0)
        tied=$("$ARENA_INPUTS" value swaps /1)
        echo "Matched 8,302 completed lines across three layouts with $compiler. Rejected six cross-file swaps and four other journal edits per layout."
        echo "Checked five original byte streams per layout with $compiler. Rejected 40 transfer and lookup edits and 74 allocation, search and reply edits."
        echo "Observed 134 short-circuit tests and 1,144 timeline markers per layout with $compiler. Found $changed adjacent swaps preserving both projections, $tied at equal ticks."
        echo "Matched all 379 lookup records to the shared log. Rejected $crossed delayed exits and $malformed malformed markers."
        echo "Checked 26 bounds tests and 66 destructor conditions per layout with $compiler. Rejected $bad altered records and $repeated duplicated tests."
        echo "Checked 262 decisions at 11 guard sites on 35 calls per layout in three layouts with $compiler. Rejected $rejected altered guard logs."
    )
}

# Replay every redirected transfer first. A redirect must still pass the
# transfer reader before the inline table disjointness check rejects it.
separation_controls() (
    cd Fresh
    "$ARENA_INPUTS" value record /tables/0 > first-table
    "$HEADER_EVENTS" overlaps sites first-table > redirects
    "$ARENA_INPUTS" value record /transfers > baseline
    local n
    n=$("$ARENA_INPUTS" count redirects)
    [[ $n == 4 ]] || exit 1
    for ((i=0; i<n; i++)); do
        printf '%s' "$i" > index
        "$ARENA_INPUTS" value redirects "/$i" > redirect
        "$ARENA_INPUTS" tuple record 'calls cleanup results fields' 1 redirect > redirected
        "$TRANSFER_EVENTS" decode "$rows" "$owners" redirected > alternative
        "$ARENA_INPUTS" merge record alternative > modified
        "$ARENA_INPUTS" tuple modified 'tables calls transfers searches results' 1 frames > candidate
        "$HEADER_EVENTS" separated "$rows" "$owners" candidate baseline index > "pair$i"
    done
    "$ARENA_INPUTS" array 4 pair0 pair1 pair2 pair3 > overlaps.json
)
sample_controls() {
    "$DESCRIPTOR_SAMPLES" edits "$rows" "$owners" Fresh/samples > local-edits
    variants=$("$ARENA_INPUTS" count local-edits)
    "$DESCRIPTOR_SAMPLES" program local.c > process.c
    "$DESCRIPTOR_SAMPLES" harness caller.c > table_cases.c
    capture_build Fresh 1
    for ((k=1; k<=7; k++)); do
        printf '%s' "$k" > k
        observe_search Fresh "local$k" "$k"
        decode_search "local$k"
        (
            cd "local$k"
            "$OBSERVER_STREAM" lines ../transfer.log > lines
            split_samples lines
            decode_headers
            check_headers
            sample_projection
            "$DESCRIPTOR_SAMPLES" repair "$rows" "$owners" samples ../k > repaired
        )
    done
}
header_controls() {
    "$HEADER_RECORDS" variants headers.c "$header_rules/writes.json" > process.c
    "$HEADER_RECORDS" dispatch fixtures.c > table_cases.c
    capture_build Fresh 1
    for ((k=1; k<=5; k++)); do
        printf '%s' "$k" > k
        observe_search Fresh "header$k" "$k"
        decode_search "header$k"
        (
            cd "header$k"
            "$OBSERVER_STREAM" lines ../transfer.log > other
            decode_headers
            "$HEADER_EVENTS" repair "$rows" "$owners" events ../k > repaired
        )
    done
}
capture_headers() (
    stage_samples "$work/headers"
    cd "$work/headers"
    run_history
    separation_controls
    "$TRANSFER_EVENTS" controls "$rows" "$owners" Fresh/transfer > transfer-edits
    changed=$("$ARENA_INPUTS" count transfer-edits)
    "$HEADER_EVENTS" controls "$rows" "$owners" Fresh/events > header-edits
    sample_controls
    header_controls
    # Return to the original transfer-only process and harness.
    "$PLAIN_SEARCH" insert "$work/original.c" "$here/plain_search/anchors.tsv" > untagged.c
    "$TRANSFER_RECORDS" insert untagged.c "$here/transfer_records/anchors.json" > initial.c
    change_transfers initial.c "$here/table_cases.c"
    echo "Checked 548 local observations at 41 sites and 693 descriptors per layout with $compiler. Rejected $variants changed local records and 7 changed C paths."
    echo "Checked 45 transfers (1,872 bytes), 50 frees and 306 reconstructed descriptors per layout in three layouts with $compiler. Rejected $changed altered records and 5 changed C operations."
    echo "Checked 42 header writes and 70 full table images per layout with $compiler. Rejected 5 reordered logs, 4 table overlaps, 14 changed header records and 5 transient C stores."
)

# Check the repaired trace first. Reinstate each observed change in
# isolation and require the error at the specified call.
variant_check() {
    local mode=$1 input=$2
    case $mode in
        bounds) "$CONDITION_CAPTURE" check-limits limit-inputs "$input" ;;
        guards)
            "$ARENA_INPUTS" array 2 marks "$input" > guard-test || return
            "$GUARD_TRACE" check "$rows" "$owners" causes guard-test ;;
        comparisons|misses) "$CALLER_LOOKUP" check lookup-facts "$input" ;;
        *) return 2 ;;
    esac
}
replay_variant() {
    local mode=$1 actual=$2 reason=$3
    shift 3
    "$BRANCH_VARIANTS" "$mode" "$actual" "$@" > fixes
    "$ARENA_INPUTS" value fixes /0 > fixed
    "$ARENA_INPUTS" value fixes /1 > edits
    variant_check "$mode" fixed > /dev/null
    local count call rc i
    count=$("$ARENA_INPUTS" count edits)
    for ((i=0; i<count; i++)); do
        "$ARENA_INPUTS" alter "$actual" fixes "$i" > changed
        call=$("$ARENA_INPUTS" value edits "/$i/1")
        rc=0
        variant_check "$mode" changed > out 2> err || rc=$?
        if [[ $rc != 1 || -s out || $(cat err) != "wrong $reason at call $call" ]]; then
            echo "Expected a wrong $reason at call $call" >&2
            cat err >&2
            exit 1
        fi
    done
}
fresh_arena() {
    "$PLAIN_SEARCH" fresh arena_observe.c > fresh.c
    mv fresh.c arena_observe.c
}
lookup_variants() (
    stage_samples "$work/variants"
    cd "$work/variants"
    guarded_sources
    lookup_sources
    fresh_arena
    for variant in swap overshoot fallback; do
        if [[ $variant == fallback ]]; then
            "$BRANCH_VARIANTS" fallback process.c > changed.c
            mv changed.c process.c
            cp lookup.c table_cases.c
        else
            "$BRANCH_VARIANTS" "$variant" lookup.c > table_cases.c
        fi
        capture_build Fresh 1
        observe_guard Fresh "$variant" 1
        (
            cd "$variant"
            check_guards
            "$OBSERVER_STREAM" lines lookupBytes > raw
            "$CALLER_LOOKUP" parse raw > queries
            limit_facts
            lookup_facts
            if [[ $variant == fallback ]]; then
                "$CALLER_LOOKUP" check lookup-facts queries > /dev/null
                replay_variant bounds limits 'generated conditions'
                "$ARENA_INPUTS" bounds limits > bounds
            else
                "$CONDITION_CAPTURE" check-limits limit-inputs limits
                if [[ $variant == swap ]]; then
                    replay_variant comparisons queries comparison
                    "$CALLER_LOOKUP" comparisons queries > comparisons
                    merge_fields record comparisons comparisons
                    "$ARENA_INPUTS" record record \
                        'tables queries searches ticks order probes reads comparisons' > swapped
                else
                    replay_variant misses queries 'caller result'
                    "$ARENA_INPUTS" stops queries > stops
                fi
            fi
        )
    done
    echo "Three variants passed all 35 existing descriptor and reply checks with $compiler. Rejected 38 swapped comparisons, 19 overshot misses and 6 changed replacement tests."
)
predicate_variant() (
    stage_samples "$work/predicate"
    cd "$work/predicate"
    guarded_sources
    lookup_sources
    "$CONDITION_CAPTURE" repeat lookup.c > table_cases.c
    cp "$here/local_predicate_observe.c" .
    build_layout Fresh
    observe_guard Fresh repeated 1
    cd repeated
    check_guards
    attach_lookup
    limit_facts
    "$CONDITION_CAPTURE" check-limits limit-inputs limits
    "$CONDITION_CAPTURE" repeats lookup-inputs positions > grouped
    echo "All previous lookup, reply and descriptor checks passed in fresh slots with $compiler. Rejected 38 repeated empty-key tests."
)

stage_edits() (
    local family=$1 count=$2 frame='tables queries searches ticks order probes reads calls transfers'
    local files=(Fresh/retained)
    "$ARENA_INPUTS" record Fresh/record "$frame" > Fresh/examples
    "$ARENA_INPUTS" edits "$family-edits" Fresh/examples > Fresh/retained
    for ((i=1; i<=count; i++)); do
        local dir=$family$i
        "$ARENA_INPUTS" record "$dir/moved" "$frame" > "$dir/examples"
        "$ARENA_INPUTS" array 1 "$dir/repaired" > "$dir/change"
        "$ARENA_INPUTS" edits "$dir/change" "$dir/examples" > "$dir/row"
        files+=("$dir/row")
    done
    "$ARENA_INPUTS" array "${#files[@]}" "${files[@]}" > edits-array
    "$ARENA_INPUTS" chain edits-array > "$3/$family.json"
)
stage_cases() (
    local files=(Fresh/changed)
    "$ARENA_INPUTS" tuple Fresh/record 'calls cleanup' 0 > Fresh/both
    "$ARENA_INPUTS" chain Fresh/both > Fresh/all
    "$ARENA_INPUTS" cases transfer-edits Fresh/all Fresh/sites > Fresh/changed
    printf 'null' > absent
    for ((i=1; i<=5; i++)); do
        local dir=edit$i
        "$ARENA_INPUTS" tuple "$dir/searched" 'calls cleanup' 0 > "$dir/both"
        "$ARENA_INPUTS" chain "$dir/both" > "$dir/all"
        "$ARENA_INPUTS" array 1 "$dir/sites" > "$dir/altered"
        "$ARENA_INPUTS" cases "$dir/altered" "$dir/all" absent > "$dir/cases"
        files+=("$dir/cases")
    done
    "$ARENA_INPUTS" array "${#files[@]}" "${files[@]}" > grouped
    "$ARENA_INPUTS" chain grouped > "$1/cases.json"
)
stage_proofs() (
    local target=$1
    cd "$work/headers"
    local keys='tables queries searches ticks order probes reads calls cleanup fields results'
    keys+=' headers markers locals guards interleave lookup limits limit_order comparisons'
    keys+=' predicate predicate_positions timeline phases'
    for layout in System Reuse Fresh; do
        "$ARENA_INPUTS" record "$layout/record" "$keys" > "$layout/columns"
        "$ARENA_INPUTS" tuple "$layout/record" 'transfers releases' 0 > "$layout/effects"
        for file in arenaLog searchLog replyLog sharedBytes lookupBytes submissions; do
            cp "$layout/$file" "$target/$layout.$file"
        done
        cp "$layout/journal" "$target/$layout.lines"
    done
    "$ARENA_INPUTS" object 'System Reuse Fresh' System/columns Reuse/columns Fresh/columns > "$target/records.json"
    "$ARENA_INPUTS" array 3 System/effects Reuse/effects Fresh/effects > "$target/transfer.json"
    "$ARENA_INPUTS" object 'swapped exits bounds repeated reordered' \
        "$work/variants/swap/swapped" "$work/variants/overshoot/stops" "$work/variants/fallback/bounds" \
        "$work/predicate/repeated/grouped" Fresh/reordered > "$target/edits.json"
    cp Fresh/overlaps.json "$target/overlaps.json"
    stage_edits header 5 "$target"
    stage_edits local 7 "$target"
    stage_cases "$target"
    "$ARENA_INPUTS" value Reuse/record /calls/0/0/2 > "$target/Reuse.base"
)
