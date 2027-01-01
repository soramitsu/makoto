# Read each Clang unit once. Keep the original declarations available for
# the independent C semantics and never pass an edited source to the linker.
site_tools() {
    build_capture_tool table_inputs TABLE_INPUTS
    build_capture_tool table_syntax TABLE_SYNTAX
    build_capture_tool memory_walk MEMORY_WALK
    build_capture_tool memory_sites MEMORY_SITES
    build_capture_tool stdio_inventory STDIO_INVENTORY
    build_capture_tool probe_placement PROBE_PLACEMENT
    walk=$here/memory_walk
    audit=$here/memory_sites
    edges=$here/stdio_inventory/observer_edges.jsonl
    rules=$here/probe_placement/rules.jsonl
}
raw_sources() {
    mkdir "$1"
    cp "$work/original.c" "$1/process.c"
    cp "$here"/{table_cases,payload_observe,arena_observe}.c "$1/"
}
discard_intermediate_sources() {
    rm headers.c fixtures.c local.c caller.c guarded.c guarded_caller.c lookup.c conditions.c
}
stage_c_units() {
    raw_sources "$1/raw"
    stage_samples "$1/observed"
    (
        cd "$1/observed"
        install_journal
        discard_intermediate_sources
    )
}
fresh_slots() (
    cd "$1"
    "$PLAIN_SEARCH" fresh arena_observe.c > fresh.c
    mv fresh.c arena_observe.c
)
clang_unit() {
    local src=$1 layout=$2
    local flags=(-std=c11 -O2 -Wall -Wextra -Werror -DCAPTURE_PAYLOADS -DCAPTURE_ARENA -DCAPTURE_ARENA_FIELDS)
    if [[ $layout != System ]]; then flags+=(-DREUSE_ARENA); fi
    if (( sanitize )); then flags+=(-fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer); fi
    (cd "$src" && cc "${flags[@]}" -fsyntax-only -Xclang -ast-dump=json table_cases.c) > ast
    "$TABLE_INPUTS" declarations ast > declarations
    rm ast
}
parse_unit() (
    local src=$1 layout=$2 dir=$3 mode=$4 clock=$5 variant=original rejected
    mkdir "$dir"
    cd "$dir"
    clang_unit "$src" "$layout"
    if [[ $mode == observed ]]; then variant=observed; fi
    if (( clock )); then mode+=-controls; fi
    "$TABLE_SYNTAX" "$mode" declarations > syntax
    if (( clock )); then
        rejected=$("$ARENA_INPUTS" value syntax /0)
        echo "Rejected $rejected mutations of $variant clock syntax."
    fi
    "$ARENA_INPUTS" value syntax /1 > projected
    "$MEMORY_WALK" closure projected > graph
    "$TABLE_INPUTS" bodies declarations projected graph > bodies
    "$TABLE_SYNTAX" typed bodies > typed
    "$TABLE_INPUTS" assemble projected graph typed > data
    "$ARENA_INPUTS" value graph /0 > reached
    "$ARENA_INPUTS" value graph /2 > loads
    rm syntax projected bodies typed
)
check_pair() {
    local dir=$1 layout=$2 mode=system checks=check
    if [[ $layout != System ]]; then mode=reuse; fi
    if (( readback )); then mode+=-readback; checks=readback; fi
    "$MEMORY_WALK" "$mode" "$dir/before/data" "$dir/after/data" \
        "$walk/probes.json" "$walk/moves.jsonl" > "$dir/report"
    "$MEMORY_SITES" "$checks" "$dir/before/data" "$dir/after/data" \
        "$audit/expectations.jsonl" "$audit/loads.jsonl" "$audit/decisions.jsonl" > /dev/null
}
source_set() (
    cd "$1"
    set -- *.c
    "$TABLE_INPUTS" sources "$#" "$@"
)
stdio_project() (
    local src=$1 layout=$2 mode=$3
    clang_unit "$src" "$layout"
    "$STDIO_INVENTORY" "$mode" "$edges" declarations
    rm declarations
)
stdio_compare() {
    local mode=journal
    if (( readback )); then mode=readback; fi
    stdio_project "$1" "$2" "$mode" > after
    "$STDIO_INVENTORY" "$2" before after "$1/arena_observe.c"
}
# Each control reparses a single changed file. A crash, compiler error or
# an unrelated refusal must not count as detecting the intended change.
site_mutations() {
    local kind=$1 src=$2 dir=$3 layout=$4 n i name reason rc
    n=$("$ARENA_INPUTS" count edits)
    for ((i=0; i<n; i++)); do
        name=$("$ARENA_INPUTS" text edits "/$i/0")
        reason=$("$ARENA_INPUTS" text edits "/$i/2")
        [[ $name != */* && $name == *.c && -f $src/$name && -n $reason ]] || exit 1
        cp "$src/$name" saved
        "$ARENA_INPUTS" text edits "/$i/1" > "$src/$name"
        # Keep errexit enabled in the subshell. Conditional shell functions
        # suppress it even inside nested syntax and paired passes.
        set +e
        (
            set -e
            if [[ $kind == stdio ]]; then
                stdio_compare "$src" "$layout"
            else
                parse_unit "$src" System "$dir/after" observed 0
                check_pair "$dir" System
            fi
        ) > output 2> diagnostic
        rc=$?
        set -e
        mv saved "$src/$name"
        if [[ $kind != stdio ]]; then rm -r "$dir/after"; fi
        if [[ $rc != 1 || -s output ]] ||
           { [[ $kind == stdio ]] && [[ $(cat diagnostic) != "$reason" ]]; } ||
           [[ $(cat diagnostic) != *"$reason"* ]]; then
            echo "Expected refusal for $name ($reason)" >&2
            cat diagnostic >&2
            exit 1
        fi
    done
    echo "$n" > rejected
}
stdio_sites() (
    local src=$1 layout=$2 controls=$3 dir=$4
    mkdir "$dir" "$dir/sources"
    cd "$dir"
    cp "$src"/*.c sources/
    "$STDIO_INVENTORY" strip "$src/table_cases.c" > sources/table_cases.c
    "$OUTPUT_JOURNAL" prepare sources/table_cases.c > rebuilt
    cmp rebuilt "$src/table_cases.c"
    if (( readback )); then
        "$SUBMISSION_TRACE" install "$here/local_output_observe.c" > observer
        cmp "$here/local_submission_observe.c" "$src/local_submission_observe.c"
    else
        cp "$here/local_output_observe.c" observer
    fi
    cmp observer "$src/local_output_observe.c"
    stdio_project "$dir/sources" "$layout" source > before
    mv rebuilt sources/table_cases.c
    stdio_compare "$dir/sources" "$layout" > stats
    if (( controls )); then
        "$STDIO_INVENTORY" controls sources/{local_output_observe,arena_observe,plain_observe,table_cases}.c > edits
        site_mutations stdio "$dir/sources" "$dir" "$layout"
        "$ARENA_INPUTS" object controls rejected > extra
    else
        printf '{}' > extra
    fi
    "$TABLE_INPUTS" stats stats extra > summary
)

before_build() (
    local src=$PWD layout=$1 dir=$work/precompile-$1 mode=check count writes loads
    mkdir "$dir"
    cd "$dir"
    source_set "$src" > saved
    stdio_sites "$src" "$layout" 0 "$dir/stdio"
    raw_sources "$dir/raw"
    if [[ $layout == Fresh ]]; then fresh_slots "$dir/raw"; fi
    parse_unit "$dir/raw" "$layout" "$dir/before" plain 0
    parse_unit "$src" "$layout" "$dir/after" observed 0
    check_pair "$dir" "$layout"
    if [[ $layout == System ]]; then mode=controls; fi
    count=$("$PROBE_PLACEMENT" "$mode" "$sample_sites" "$rules" after/probes)
    if [[ $mode == controls ]]; then echo "Rejected $count altered probe trees."; fi
    source_set "$src" > current
    cmp saved current
    writes=$("$ARENA_INPUTS" value stdio/stats /writes)
    loads=$("$ARENA_INPUTS" value report /2/loads)
    echo "$layout checked $writes write sites, $loads lvalue conversions, 42 local samples, six header and nine search sites before compilation."
    cd "$src"
    rm -r "$dir"
)
site_audit() (
    local layout clock a b loads mem updates dir=$work/sites
    mkdir "$dir"
    cd "$dir"
    stage_c_units "$dir"
    for layout in System Reuse Fresh; do
        clock=0
        if [[ $layout == System ]]; then clock=$controls; fi
        if [[ $layout == Fresh ]]; then
            fresh_slots "$dir/raw"
            fresh_slots "$dir/observed"
        fi
        if (( stdio )); then
            stdio_sites "$dir/observed" "$layout" "$clock" "$dir/io"
            echo "$layout $(cat io/summary)"
            rm -r io
            continue
        fi
        parse_unit "$dir/raw" "$layout" "$dir/before" plain "$clock"
        parse_unit "$dir/observed" "$layout" "$dir/after" observed "$clock"
        check_pair "$dir" "$layout"
        a=$("$ARENA_INPUTS" value report /0)
        b=$("$ARENA_INPUTS" value report /1)
        loads=$("$ARENA_INPUTS" value report /2/loads)
        mem=$("$ARENA_INPUTS" value report /2/memory)
        updates=$("$ARENA_INPUTS" value report /2/updates)
        echo "$layout matched $loads lvalue conversions including $mem member, subscript or dereference reads, plus $updates updates."
        echo "$layout reached $a original and $b observed C definitions. Matched 27 generated bodies, main and both release helpers."
        echo "Checked $(cat before/loads) original and $(cat after/loads) observed byte-load sites, including the generated load and the caller's hash byte."
        rm -r after
        if (( clock )); then
            source_set observed > sources
            "$MEMORY_SITES" controls sources "$audit/controls.jsonl" > edits
            site_mutations memory "$dir/observed" "$dir" "$layout"
            echo "Rejected $(cat rejected) changed System translation units."
        fi
        rm -r before
    done
    if (( !stdio )); then
        echo "Checked shared clocks, descriptor returns, 11 guard sites, four limits and three predicate operands."
        echo "Checked two library moves, four bracketed assignments, two release sites and one caller comparison per layout."
    fi
)
