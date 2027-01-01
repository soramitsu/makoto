# Shared C capture driver. All values passed between native readers are
# files. Neither shell arithmetic nor a floating-point parser sees any
# address, descriptor word or projected observer record.
build_capture_tool() {
    local package=$1 variable=$2
    if [[ -n ${!variable:-} ]]; then return 0; fi
    local folder=$work/tools/$package
    mkdir -p "$folder"
    cp -R "$here/$package"/{src,Kamotsu.toml} "$folder/"
    "${KAMOTSU:-kamotsu}" --package "$folder" build >&2
    printf -v "$variable" '%s' "$folder/target/debug/$package"
    export "$variable"
}
capture_tools() {
    build_capture_tool arena_inputs ARENA_INPUTS
    "$ARENA_INPUTS" pin "$history/process.c" > "$work/original.c"
    if [[ ${stage:-} == --stage-local ]]; then return 0; fi
    build_capture_tool arena_replay ARENA_REPLAY
    build_capture_tool table_replay TABLE_REPLAY
    build_capture_tool payload_trace PAYLOAD_TRACE
    build_capture_tool observer_stream OBSERVER_STREAM
    rows=$work/rows
    owners=$work/owners
    "$PAYLOAD_TRACE" check "$history/table_cases.json" "$history/payload_owners.json" >/dev/null
    "$ARENA_INPUTS" compact "$history/table_cases.json" > "$rows"
    "$ARENA_INPUTS" compact "$history/payload_owners.json" > "$owners"
    "$TABLE_REPLAY" inputs "$rows" > "$work/commands"
    read -r length < "$work/commands"
    [[ $length == 35 && $length == "$("$ARENA_INPUTS" count "$rows")" ]] || exit 1
    tail -n +2 "$work/commands" > "$work/steps"
    compiler='ordinary C'
    if (( sanitize )); then compiler='ASan and UBSan'; fi
}
capture_build() {
    local layout=$1 fields=$2
    local flags=(-std=c11 -O2 -Wall -Wextra -Werror -DCAPTURE_PAYLOADS -DCAPTURE_ARENA)
    if [[ $layout != System ]]; then flags+=(-DREUSE_ARENA); fi
    if (( fields )); then flags+=(-DCAPTURE_ARENA_FIELDS); fi
    if (( sanitize )); then flags+=(-fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer); fi
    cc "${flags[@]}" table_cases.c -o observe
}

commands() {
    local count=$1 edit=${2:-}
    printf '%s\n' "$count"
    if [[ $edit ]]; then printf '%s ' "$edit"; fi
    if (( count )); then head -n "$count" "$work/steps"; fi
}
observe_calls() {
    local layout=$1 n=$2 fields=$3 destination=$4 edit=${5:-}
    mkdir "$destination"
    commands "$n" "$edit" > input
    # Readback checks use pread and require seekable, readable streams.
    : > replies
    : > allocations
    if (( ${readback:-0} )); then
        ./observe < input 1<> replies 2<> allocations
    else
        ./observe < input > replies 2> allocations
    fi
    decode_observation "$layout" "$n" "$fields" "$destination"
}
decode_observation() {
    local layout=$1 n=$2 fields=$3 destination=$4
    (
        cd "$destination"
        "$ARENA_INPUTS" prefix "$rows" "$n" > selected
        if (( n )); then
            "$OBSERVER_STREAM" lines ../replies > lines
            "$TABLE_REPLAY" proof-lines lines > actual
            "$TABLE_REPLAY" compare selected actual > requests
        else
            printf '[]' > requests
        fi
        "$OBSERVER_STREAM" answers selected requests > canonical
        cmp ../replies canonical
        printf '%s' "$n" > n
        "$OBSERVER_STREAM" owners "$owners" n > expected
        if [[ $layout == Reuse ]]; then printf '\001'; else printf '\000'; fi > flags
        if (( fields )); then printf '\001'; else printf '\000'; fi >> flags
        "$OBSERVER_STREAM" arena ../allocations expected flags > observed
        "$ARENA_INPUTS" observe observed "$n" "$fields" > replay
        "$ARENA_REPLAY" replay "$rows" "$owners" replay > descriptors
        cp ../allocations arenaLog
        cp ../replies replyLog
    )
}
collect_prefixes() {
    local fields=$1
    local paths=()
    for ((n=0; n<=length; n++)); do
        observe_calls Reuse "$n" "$fields" "p$n"
        paths+=("p$n/prefix.json")
    done
    "$ARENA_INPUTS" array "${#paths[@]}" "${paths[@]}" > prefixes
}

capture_arena() (
    mkdir "$work/arena"
    cd "$work/arena"
    cp "$work/original.c" process.c
    cp "$here"/{table_cases,payload_observe,arena_observe}.c .
    capture_build System 1
    observe_calls System "$length" 1 System
    capture_build Reuse 1
    collect_prefixes 1
    "$ARENA_REPLAY" collect "$rows" "$owners" prefixes > "$work/ledger"
    for ((k=0; k<4; k++)); do
        printf '%s' "$k" > k
        "$ARENA_REPLAY" release k "$work/original.c" > edit
        read -r n < edit
        tail -n +2 edit > process.c
        capture_build Reuse 0
        commands "$n" > input
        rc=0
        ./observe < input > out 2> err || rc=$?
        printf '%s' "$rc" > rc
        "$ARENA_REPLAY" response k err rc
    done
    changed=$("$ARENA_REPLAY" addresses "$rows" "$owners" "$work/ledger")
    echo "Matched system allocations and $((length+1)) shared arena prefixes with $compiler. Rejected $changed altered address traces and caught 4 changed C release arguments."
    printf '[]' > empty
    printf 'null' > absent
    "$ARENA_INPUTS" value "p$length/record.json" /fields > descriptors
    "$ARENA_INPUTS" array 4 "p$length/calls.json" empty absent descriptors > fields
    count=$("$ARENA_REPLAY" replay "$rows" "$owners" fields)
    changed=$("$ARENA_REPLAY" fields "$rows" "$owners" fields)
    echo "Checked $count live descriptors in each full run. Rejected $changed altered field captures."
    "$ARENA_INPUTS" object 'System Slab' System/record.json "p$length/record.json" > "$work/heaps"
)

# The untagged observations are also the inputs for the transfer and
# table-header readers. Keep each process's addresses with its own logs.
stage_search() {
    local dir=$1
    mkdir "$dir"
    "$PLAIN_SEARCH" insert "$work/original.c" "$here/plain_search/anchors.tsv" > "$dir/process.c"
    cp "$here"/{table_cases,payload_observe,plain_observe,arena_observe}.c "$dir/"
}
build_layout() {
    if [[ $1 == Fresh ]]; then
        "$PLAIN_SEARCH" fresh arena_observe.c > fresh.c
        mv fresh.c arena_observe.c
    fi
    if (( ${check_sites:-0} )); then before_build "$1"; fi
    capture_build "$1" 1
}
observe_search() {
    local layout=$1 dst=$2 edit=${3:-}
    if [[ -f plain.search ]]; then rm plain.search; fi
    if [[ -f transfer.log ]]; then rm transfer.log; fi
    if [[ -f lookup.log ]]; then rm lookup.log; fi
    observe_calls "$layout" "$length" 1 "$dst" "$edit"
    if [[ $layout == Fresh ]]; then "$PLAIN_SEARCH" fresh-check "$dst/calls.json"; fi
    mv plain.search "$dst/searchLog"
    read_search "$dst"
}
read_search() {
    local dst=$1
    "$OBSERVER_STREAM" search "$dst/searchLog" > "$dst/search"
    "$ARENA_INPUTS" array 2 "$dst/calls.json" "$dst/search" > "$dst/search.json"
}
decode_search() {
    local dst=$1
    "$PLAIN_SEARCH" decode "$rows" "$owners" "$dst/search.json" > "$dst/decoded"
    "$ARENA_INPUTS" merge "$dst/record.json" "$dst/decoded" > "$dst/searched"
}
capture_plain() (
    stage_search "$work/plain"
    cd "$work/plain"
    for layout in System Reuse Fresh; do
        build_layout "$layout"
        observe_search "$layout" "$layout"
        decode_search "$layout"
        "$ARENA_INPUTS" record "$layout/searched" \
            'tables queries searches ticks order probes reads calls cleanup fields results' > "$layout/projected"
    done
    "$ARENA_INPUTS" object 'System Reuse Fresh' System/projected Reuse/projected Fresh/projected > "$work/plain.json"
    "$ARENA_INPUTS" value Reuse/searched /reads > reads
    "$PLAIN_SEARCH" reuse-check reads
    changed=$("$PLAIN_SEARCH" recordings "$rows" "$owners" Fresh/search.json)
    "$PLAIN_SEARCH" controls process.c > altered.c
    mv altered.c process.c
    "$PLAIN_SEARCH" dispatch table_cases.c > caller.c
    mv caller.c table_cases.c
    capture_build Fresh 1
    for ((k=1; k<=5; k++)); do
        printf '%s' "$k" > k
        observe_search Fresh "edit$k" "$k"
        "$PLAIN_SEARCH" refuse "$rows" "$owners" "edit$k/search.json" k
    done
    echo "Matched 35 untagged searches, 56 probes and 136 key reads per layout with $compiler. Checked system, reused and fresh addresses. Rejected $changed changed records and 5 changed C operands."
)

check_origins() (
    "$ARENA_INPUTS" compact "$1" > "$work/portable"
    "$ARENA_REPLAY" portable "$rows" "$owners" "$work/portable" >/dev/null
    mkdir "$work/origins"
    cd "$work/origins"
    local rules=$here/provenance_tags
    "$PROVENANCE_TAGS" process "$work/original.c" "$rules/types.json" "$rules/before.json" \
        "$rules/table.json" > process.c
    cp "$here"/{arena_observe,provenance_observe}.c .
    "$PROVENANCE_TAGS" driver "$here/table_cases.c" "$rules/driver.json" > table_cases.c
    "$PROVENANCE_TAGS" observer "$here/payload_observe.c" "$rules/observer.json" > payload_observe.c
    "$PROVENANCE_TAGS" reads "$rows" "$owners" > key_reads.inc
    capture_build System 0
    observe_calls System "$length" 0 System
    "$PROVENANCE_TAGS" coverage counts >/dev/null
    rm counts
    capture_build Reuse 0
    collect_prefixes 0
    "$PROVENANCE_TAGS" prefixes "$work/portable" prefixes
    summary=$("$PROVENANCE_TAGS" coverage counts)
    rm counts
    for ((k=1; k<=7; k++)); do
        printf '%s' "$k" > k
        n=$("$PROVENANCE_TAGS" control "$rules/controls.tsv" k)
        commands "$n" > input
        rc=0
        ./observe "$k" < input > out 2> err || rc=$?
        printf '%s' "$rc" > rc
        "$PROVENANCE_TAGS" response "$rules/controls.tsv" k rc err
    done
    echo "Matched allocation IDs for system allocation and $((length+1)) arena prefixes with $compiler. Each full run checked $summary. Rejected 7 altered C origins."
)

stage_transfers() {
    local dir=$1
    stage_search "$dir"
    "$TRANSFER_RECORDS" insert "$dir/process.c" "$here/transfer_records/anchors.json" > "$dir/changed.c"
    mv "$dir/changed.c" "$dir/process.c"
    cp "$here/transfer_observe.c" "$dir/"
}
transfer_observations() {
    local layout=$1 dst=$2 edit=${3:-}
    observe_search "$layout" "$dst" "$edit"
    decode_search "$dst"
    "$OBSERVER_STREAM" lines transfer.log > "$dst/raw"
    "$TRANSFER_RECORDS" records "$dst/raw" > "$dst/sites"
    "$ARENA_INPUTS" tuple "$dst/searched" 'calls cleanup results fields' 1 "$dst/sites" > "$dst/transfer"
}
decode_transfers() {
    local dir=$1
    "$TRANSFER_EVENTS" decode "$rows" "$owners" "$dir/transfer" > "$dir/moves"
    "$ARENA_INPUTS" merge "$dir/searched" "$dir/moves" > "$dir/moved"
}
change_transfers() {
    "$TRANSFER_RECORDS" controls "$1" "$rows" > altered.c
    mv altered.c process.c
    "$TRANSFER_RECORDS" dispatch "$2" > caller.c
    mv caller.c table_cases.c
    capture_build Fresh 1
    for ((k=1; k<=5; k++)); do
        printf '%s' "$k" > k
        transfer_observations Fresh "edit$k" "$k"
        "$TRANSFER_EVENTS" refuse "$rows" "$owners" "edit$k/transfer" k
    done
}
capture_transfers() (
    stage_transfers "$work/transfers"
    cd "$work/transfers"
    for layout in System Reuse Fresh; do
        build_layout "$layout"
        transfer_observations "$layout" "$layout"
        decode_transfers "$layout"
    done
    "$TRANSFER_EVENTS" controls "$rows" "$owners" Fresh/transfer > altered
    changed=$("$ARENA_INPUTS" count altered)
    change_transfers process.c table_cases.c
    echo "Checked 45 transfers (1,872 bytes), 50 frees and 306 reconstructed descriptors per layout in three layouts with $compiler. Rejected $changed altered records and 5 changed C operations."
)
