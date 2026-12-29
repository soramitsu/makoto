# Shared process calls for live replay and read-only archived input checks.
# Keep original input bytes, including the independently pinned inventory.
borrow_input() {
    local name=$1 source=$2 count=$3 saved=$4 item="$work/observations/$1"
    if [[ $bundle ]]; then
        mkdir "$item"
        cmp "$source" "$saved/$name.mkt"
        cp "$saved/$name.mkt" "$item/main.mkt"
        cp "$saved/$name.core.json" "$item/core.json"
        cp "$saved/$name.inventory.json" "$item/inventory"
        : > "$item/main.spec.mkt"
        cp "$item/inventory" "$item/inventory.json"
    else
        loan_observe "$item" "$source" "$count" "$definitions"
    fi
}

save_triple() {
    local item="$work/observations/$1"
    cp "$item/main.mkt" "$save/$1.mkt"
    cp "$item/core.json" "$save/$1.core.json"
    cp "$item/inventory" "$save/$1.inventory.json"
}

borrow_observe() {
    local name variant label count item saved bytes
    while read -r name variant label count; do
        item="$work/observations/$name"
        saved="$bundle/s1/nested"
        if [[ $dispatch && ($name == Dispatch || $name == Conflict) ]]; then saved=$dispatch; fi
        loan_source "$name" > "$work/source"
        borrow_input "$name" "$work/source" "$count" "$saved"
        "$loans" check "$name" "$pins" "$item/core.json" "$item/inventory" "$definitions" "$prelude"
        if (( offline )); then
            "$driver" statements "$item/inventory" "$definitions" "$prelude" > "$item/statements.json"
        else
            bytes=$(wc -c < "$item/core.json")
            printf '%s matched %d obligations and %d Core bytes.\n' "$name" "$count" "$bytes"
        fi
        if (( verify )); then verify_release "$item" "$definitions" "$work/$name.opens" pure; fi
        "$loans" witness "$name" "$item/core.json" "$templates/observed.lean.in" > "$item/witness"
    done < "$work/cases"
    if [[ $save ]]; then
        mkdir "$save"
        while read -r name variant label count; do save_triple "$name"; done < "$work/cases"
    fi
}

borrow_sources() {
    local chain=0 name series="$work/observations/Series" late="$work/observations/Late"
    local sources=()
    if [[ $scope == chain ]]; then chain=1; fi
    "$driver" borrow-modules "$work/observations" "$directory" "$audit" "$work/plan" "$chain"
    if [[ $scope == gate ]]; then
        "$loans" gate 6 "$pins" "$series/core.json" "$series/inventory" "$definitions" "$prelude" \
            "$series/main.mkt" "$late/core.json" "$late/inventory" > "$directory/BorrowClaims.lean"
    fi
    while IFS= read -r name; do
        [[ $name =~ ^[a-zA-Z_][a-zA-Z_0-9]*$ ]] || return 1
        if [[ ! -f $directory/$name.lean ]]; then sources+=("$nested/$name.lean"); fi
    done < "$work/generated"
    if (( ${#sources[@]} )); then cp "${sources[@]}" "$directory/"; fi
    cp "$work/Audit.lean" "$directory/"
}

borrow_prepare() {
    "$driver" borrow-plan "$scope" "$audit" "$model/proofs.json" "$pins" "$regions" \
        "$work" > "$work/summary"
    borrow_observe
    cat "$work/support" "$work/modules" "$work/generated" > "$work/replayed"
    echo Audit >> "$work/replayed"
    "$driver" schedule "$directory" "$work/replayed" "$work/support" 0 > /dev/null
}

borrow_gate() {
    local bundle=$1 roots=$2 output=$3 scope=gate offline=0 verify=0 save= dispatch=
    local directory="$work/lean"
    mkdir "$directory"
    loans_init
    borrow_prepare
    stage_support "$work/support"
    stage_modules "$work/modules"
    borrow_sources
    "$driver" borrow-closure "$directory" "$lean" "$roots" > "$work/request"
    "$loans" replay closure "$work/request" "$work/blank.spec.mkt" > "$output/closure"
    cp -R "$work/observations/Series" "$output/"
}

borrow_batch() {
    borrow_prepare
    if (( offline )); then
        stage_support "$work/support"
        stage_modules "$work/modules"
        "$loans" archive-audit "$scope" "$work/audit.json" > "$work/independent"
        cmp "$work/Audit.lean" "$work/independent"
    else
        prepare_modules
    fi
    borrow_sources
    if (( ! offline )); then
        replay_group "$work/generated" "$jobs"
        replay Audit
        cat "$work/summary"
    fi
    "$driver" borrow-report "$work" "$directory" "$pins" "$digest" "$definitions" > "$work/report"
    if (( offline )); then
        cmp "$work/report" "$bundle/borrow-$scope.json"
        "$loans" archive-log "$scope" "$work/metadata" "$bundle/borrow-$scope.log"
    fi
    "$driver" borrow-summary "$work/metadata" "$scope" "$offline"
}

same_program() {
    local file
    for file in main.mkt core.json inventory; do cmp "$1/$file" "$2/$file"; done
}

borrow_indices() {
    local index name item baseline="$work/observations/Index1" expected replays
    if (( offline )); then baseline="$base/sequence/observations/Series"; fi
    if [[ $save ]]; then mkdir "$save"; fi
    "$loans" indices series > "$work/indices"
    : > "$work/records"
    while IFS= read -r index; do
        [[ $index =~ ^[0-9]+$ ]] || return 1
        name="Index$index"
        item="$work/observations/$name"
        loan_source "$index" > "$work/source"
        borrow_input "$name" "$work/source" 16 "$bundle/s1/nested-indices"
        "$loans" index "$index" "$pins" "$baseline/core.json" "$baseline/inventory" \
            "$definitions" "$prelude" "$baseline/main.mkt" "$item/core.json" "$item/inventory"
        if (( offline )); then
            case "$index" in
                1) same_program "$baseline" "$item" ;;
                6) same_program "$base/sequence/observations/Late" "$item" ;;
            esac
            "$loans" archive-rows "$index" "$item/inventory" > "$item/rows"
        else
            loan_coverage "$item/main.mkt" 0 "$item"
            replays=$("$loans" coverage "$index" "$pins" "$item/inventory" "$item/rows")
            if [[ $save ]]; then save_triple "$name"; fi
            echo "Index $index matched Core, 16 statements and $replays successful replays."
        fi
        "$driver" borrow-row "$index" "$item/core.json" "$item/inventory" "$item/main.mkt" \
            "$item/rows" >> "$work/records"
    done < "$work/indices"
    "$driver" borrow-indices "$digest" "$work/records" "$work" > "$work/report"
    if (( offline )); then
        cmp "$work/report" "$bundle/borrow-indices.json"
        "$loans" archive-log indices "$work/metadata" "$bundle/borrow-indices.log"
        echo 'Matched 12 indexed programs, 192 formulas and 186 successful native coverage records.'
    fi
}

borrow_archive() {
    local scope work directory
    for scope in chain sequence gate indices; do
        work="$base/$scope"
        directory="$work/lean"
        mkdir -p "$directory" "$work/observations"
        if [[ $scope == indices ]]; then borrow_indices; else borrow_batch; fi
    done
    diff -r "$base/sequence/observations" "$base/gate/observations"
    echo 'Offline consistency check complete. No archived proof or compiler execution was performed.'
}
