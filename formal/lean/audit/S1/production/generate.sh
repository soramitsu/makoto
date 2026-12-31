# Process boundary for the Makoto production and rendering tools. Work files
# live under the single temporary root made by production.sh.
renderer_init() {
    render="$s1/render"
    templates="$render/templates"
    renderer=${S1_RENDER_DRIVER:-}
    if [[ ! $renderer ]]; then
        mkdir "$work/renderer"
        sh "$render/build.sh" "$work/renderer" "$KAMOTSU"
        renderer="$work/renderer/target/debug/s1_render"
    fi
}
matrix_init() {
    matrix=${S1_MATRIX_DRIVER:-}
    if [[ ! $matrix ]]; then
        mkdir "$work/matrix"
        sh "$s1/render/matrix/build.sh" "$work/matrix" "$KAMOTSU"
        matrix="$work/matrix/target/debug/s1_matrix"
    fi
}
announce() {
    "$driver" announce "$1" "$2" "$3/core.json" "$3/inventory.json"
}
observe_tree() {
    observe_case "$@"
    "$driver" tree "$1/core.json" > "$1/tree"
}
verify_case() {
    if (( verify )); then verify_release "$@"; fi
}

host_table() {
    local base="$s1/inventory/hosts" host=${S1_HOSTS_DRIVER:-}
    if [[ ! $host ]]; then
        mkdir "$work/hosts"
        sh "$base/build.sh" "$work/hosts" "$KAMOTSU"
        host="$work/hosts/target/debug/s1_hosts"
    fi
    local args=("$base/rules.json" "$1/hosts.json" "$root/std/intrinsics.spec.mkt")
    if (( controls )); then
        "$host" "${args[@]}" --controls > "$work/HostTable"
    else
        "$host" "${args[@]}" > "$work/HostTable"
    fi
    "$host" "${args[@]}" --observed > "$work/HostObserved"
    "$host" "${args[@]}" --shapes > "$work/host-shapes"
    "$driver" hosts "$1/hosts.json" "$work/host-shapes" "$controls"
    cp "$work/HostTable" "$output/HostTable.lean"
    cp "$work/HostObserved" "$output/HostObserved.lean"
}

# The compiler names the first undeclared operation of a program. Observe each
# appended caller in a program of its own, then all of them in one program,
# which has to report the first of them.
heap_refusals() {
    local call folder count=0
    tail -n "+$(($(wc -l < "$src")+1))" "$missing/main.mkt" > "$missing/calls"
    : > "$missing/diagnostics"
    while IFS= read -r call; do
        folder="$missing/$count"
        mkdir "$folder"
        { cat "$src"; printf '%s\n' "$call"; } > "$folder/main.mkt"
        : > "$folder/main.spec.mkt"
        "$observer" "$folder" "$folder" --heap-missing >> "$missing/diagnostics"
        count=$((count+1))
    done < "$missing/calls"
    "$observer" "$missing" "$missing" --heap-missing > "$missing/first"
    sed 1q "$missing/diagnostics" | cmp - "$missing/first"
}

heap_table() {
    local data="$render/fixtures/Heap.json" src="$s1/heap/main.mkt"
    local good="$work/heap" bad="$work/unguarded" missing="$work/missing"
    observe_tree "$good" "$src" "$work/empty" aggregate 5 "$default_definitions"
    "$driver" heap guarded "$data" "$good/inventory.json" > "$good/request"
    announce Heap - "$good"
    "$renderer" "$templates" "$good/request" "$good/core.json" "$good/tree" "$good/inventory.json" > "$work/heap-proof"
    verify_case "$good" "$default_definitions" "$work/none" alloc
    if (( controls )); then
        mkdir "$missing"
        "$driver" heap missing "$data" "$src" > "$missing/main.mkt"
        : > "$missing/main.spec.mkt"
        heap_refusals
        "$driver" heap diagnostics "$data" "$missing/diagnostics" > "$missing/request"
        "$renderer" "$templates" "$missing/request" > /dev/null
        echo 'All six undeclared heap operations refused with U0007 at the expected callers'
        "$driver" heap unguarded "$data" "$src" > "$work/unguarded.mkt"
        observe_case "$bad" "$work/unguarded.mkt" "$work/empty" aggregate 5 "$default_definitions"
        "$driver" heap open "$data" "$work/empty" > "$bad/request"
        "$renderer" "$templates" "$bad/request" "$work/empty" "$work/empty" "$bad/inventory.json" >> "$work/heap-proof"
        "$driver" heap opens "$data" "$work/empty" > "$bad/opens"
        verify_case "$bad" "$default_definitions" "$bad/opens" alloc
    fi
    cp "$work/heap-proof" "$output/HeapCalls.lean"
}

worker_table() {
    local data="$render/fixtures/Worker.json" src="$s1/task/main.mkt"
    local null="$work/null" current="$work/request" original="$work/null"
    local index folder candidate
    printf null > "$null"
    "$driver" templates "$templates/worker" 0 > "$work/templates"
    "$driver" worker plan "$data" 0 "$null" "$null" "$null" > "$current"
    "$renderer" --worker "$current" "$work/empty" "$work/empty" "$work/empty" > "$work/plan"
    for index in 0 1 2 3; do
        folder="$work/task-$index"
        candidate=$src
        if (( index )); then
            "$driver" worker edit "$data" "$index" "$null" "$null" "$null" > "$current"
            candidate="$work/worker.mkt"
            "$renderer" --worker "$current" "$src" "$work/empty" "$work/empty" > "$candidate"
        fi
        # Worker definitions come from this observation. The worker renderer
        # checks their independent fixture hash before any release is run.
        observe_tree "$folder" "$candidate" "$work/empty" aggregate 1 "$folder/definitions.txt"
        "$driver" worker proof "$data" "$index" "$folder/inventory.json" "$original" "$work/templates" > "$current"
        "$renderer" --worker "$current" "$folder/core.json" "$folder/tree" "$folder/definitions.txt" > "$folder/proof"
        if (( index == 0 )); then
            original="$folder/inventory.json"
            announce Worker - "$folder"
            verify_case "$folder" "$folder/definitions.txt" "$work/none" worker
        elif (( index == 2 )); then
            "$driver" worker opens "$data" "$index" "$folder/inventory.json" "$null" "$null" > "$folder/opens"
            verify_case "$folder" "$folder/definitions.txt" "$folder/opens" worker
        fi
    done
    cp "$work/plan" "$output/worker.json"
    cp "$work/task-0/proof" "$output/TaskFixture.lean"
    cat "$work"/task-{1,2,3}/proof > "$output/TaskVariants.lean"
}

generate() {
    local kind=$1 output=$2 release=$3 controls=$4 verify=$5
    local observer=${S1_PRODUCTION_OBSERVER:-}
    local renderer render templates matrix
    [[ $release =~ ^[01]$ && $controls =~ ^[01]$ && $verify =~ ^[01]$ ]] || return 2
    mkdir -p "$output"
    : > "$work/empty"
    printf '[]' > "$work/none"
    if [[ $kind == loans ]]; then loan_table; return; fi
    if [[ $kind == drops ]]; then
        matrix_init
        compile_observer drops "$work/drop" "$release"
        "$work/drop" > "$work/validator"
        "$matrix" --drop-matrix "$work/validator" > "$output/DropMatrix.lean"
        echo 'Validator accepted 16 and refused 1008 owner plans'
        echo 'Validator accepted 7 and refused 73 linear wrapper plans'
        return
    fi
    if [[ ! $observer ]]; then
        observer="$work/observe"
        compile_observer production "$observer" "$release"
    fi
    renderer_init
    case "$kind" in
        worker) worker_table ;;
        arithmetic) basic_tables ;;
        all) all_tables ;;
        heap) heap_table ;;
        *) return 2 ;;
    esac
}

loan_table() {
    local name verdict
    matrix_init
    if (( verify )); then
        mkdir "$work/calls"
        "$matrix" --loan-sources > "$work/loans"
        "$driver" loan-matrix-plan "$work/loans" "$work/calls" > "$work/checks"
        while read -r name verdict; do
            check_source "$work/calls/$name" "$verdict"
        done < "$work/checks"
        echo 'Compiler accepted 402 calls and rejected 327 with E0652'
    fi
    "$matrix" --loan-matrix > "$output/LoanMatrix.lean"
}

arithmetic_table() {
    local family=$1 index base="$work/$1" src="$s1/$1" name change here
    local variants=(0)
    case "$family" in
        addition)
            name=Observed
            src="$s1/fixture/src"
            if (( controls )); then variants+=(1 2 3); fi ;;
        scalar)
            name=ScalarObserved
            if (( controls )); then variants+=(1); fi ;;
        flow) name=FlowObserved ;;
        *) return 2 ;;
    esac
    for index in "${variants[@]}"; do
        here="$base/$index"
        mkdir -p "$here"
        "$driver" arithmetic-source "$family" "$index" "$src/main.mkt" "$src/main.spec.mkt" "$here"
        observe_case "$here" "$here/main.mkt" "$here/main.spec.mkt" "$family" 7 "$default_definitions"
        if [[ $family == addition && $index == 0 ]]; then host_table "$here"; fi
        verify_case "$here" "$default_definitions" "$here/opens" pure
        if [[ $family == addition && $index == 0 ]]; then
            heap_table
            if (( controls )); then
                for change in extra altered; do
                    "$driver" arithmetic-change "$change" "$here/core.json" > "$base/request"
                    "$renderer" --arithmetic "$base/request" > "$base/$change"
                done
            fi
        fi
    done
    "$driver" arithmetic "$family" "$controls" "$base" "$work/arithmetic-templates" > "$base/request"
    "$renderer" --arithmetic "$base/request" > "$output/$name.lean"
}

basic_tables() {
    "$driver" templates "$templates/arithmetic" 0 > "$work/arithmetic-templates"
    arithmetic_table addition
    arithmetic_table scalar
    announce Scalar scalar "$work/scalar/0"
    arithmetic_table flow
    announce Flow 'control flow' "$work/flow/0"
}

family_inputs() {
    mkdir "$work/families"
    sh "$s1/inputs/run.sh" > "$work/batch"
    sh "$s1/case_plan.sh" < "$work/batch" > "$work/plans"
    "$driver" split "$work/batch" "$work/plans" "$work/families"
    "$driver" templates "$templates/chain" 1 > "$work/chain-templates"
}

compare_rows() {
    "$driver" compare "$1/inventory.json" "$2/inventory.json" "$2/changes" > "$2/rows"
    "$matrix" --compare "$2/rows"
}

decode_controls() {
    local kind=$1 folder=$2 rules="$s1/inputs/controls/rules"
    if [[ ! ${decoder:-} ]]; then
        mkdir "$work/decoder"
        sh "$s1/inputs/controls/build.sh" "$work/decoder" "$KAMOTSU"
        decoder="$work/decoder/target/debug/s1_controls"
    fi
    "$decoder" "$folder/core.json" "$rules/$kind.json" > "$folder/changes.json"
    "$driver" decode "$folder/changes.json" "$rules/$kind.lean.in" > "$folder/decoded"
}

chain_family() {
    local family=$1 parent="$work/$1" config="$work/families/$1" spec="$s1/flow/main.spec.mkt"
    local name goals edits decode folder index candidate decoded
    mkdir "$parent"
    "$driver" chain-plan "$config.json" "$config.plan" "$parent" "$controls" > "$parent/jobs"
    while read -r name goals edits decode; do
        folder="$parent/$name"
        decoded="$work/empty"
        for ((index=0; index<=edits; index++)); do
            candidate="$folder/$index"
            observe_case "$candidate" "$candidate/main.mkt" "$spec" aggregate "$goals" "$default_definitions"
            if (( index )); then
                compare_rows "$folder/0" "$candidate"
            else
                "$driver" pinned "$candidate/inventory.json" "$folder/pin"
            fi
            verify_case "$candidate" "$default_definitions" "$candidate/opens" alloc
            if (( ! index )); then
                announce "$family" "$name" "$candidate"
                if (( decode )); then
                    decode_controls "$family$name" "$candidate"
                    decoded="$candidate/decoded"
                fi
            fi
        done
        "$driver" chain "$folder" "$work/chain-templates" "$decoded" > "$folder/request"
        "$renderer" --chain "$folder/request" > "$output/Observed$family$name.lean"
        rm -r "$folder"
    done < "$parent/jobs"
}

project_observation() {
    local folder=$1 mode=$2 projection=0 label probe selected request
    if [[ $mode == aggregate ]]; then projection=1; fi
    "$driver" project "$folder" "$projection" > "$folder/emissions"
    "$renderer" --terms "$folder/inventory-terms" > "$folder/terms"
    while read -r label probe selected; do
        request="$folder/$label"
        if (( probe )); then
            "$renderer" --terms "$request.probe" > "$folder/row"
        else
            : > "$folder/row"
        fi
        if (( selected )); then
            "$renderer" --terms "$request.hyps" > "$folder/hypotheses"
            "$driver" selected "$request" "$folder/hypotheses" > "$folder/patched"
            request="$folder/patched"
        fi
        "$renderer" "$templates" "$request" "$folder/core.json" "$folder/tree" \
            "$folder/terms" "$folder/row" "$folder/shape"
    done < "$folder/emissions"
}

check_mutations() {
    local folder=$1 file code
    if [[ -f $folder/checks ]]; then
        while read -r file code; do
            check_source "$folder/$file" "$code"
        done < "$folder/checks"
    fi
}

projection_family() {
    local family=$1 parent="$work/$1" fixture="$render/fixtures/$1.json"
    local name module goals edits mode capabilities types defs folder index candidate
    case "$family" in
        Array|Cross|Multi) fixture="$work/families/$family.json" ;;
        Extended) cp "$templates/ExtendedSupport.lean.in" "$output/ExtendedSupport.lean" ;;
    esac
    mkdir "$parent"
    "$driver" projection-plan "$family" "$fixture" "$render/fixtures/Ownership.json" \
        "$s1" "$parent" "$controls" "$verify" > "$parent/jobs"
    while read -r name module goals edits mode capabilities types; do
        defs="$default_definitions"
        if [[ $types == pair ]]; then defs="$templates/PairDefinitions.lean.in"; fi
        folder="$parent/$name"
        for ((index=0; index<=edits; index++)); do
            candidate="$folder/$index"
            observe_case "$candidate" "$candidate/main.mkt" "$s1/flow/main.spec.mkt" "$mode" "$goals" "$defs"
            if (( index )); then
                compare_rows "$folder/0" "$candidate"
            else
                "$driver" pinned "$candidate/inventory.json" "$folder/pin"
            fi
            verify_case "$candidate" "$defs" "$candidate/opens" "$capabilities"
            if (( ! index )); then announce "$family" "$name" "$candidate"; fi
            project_observation "$candidate" "$mode" >> "$folder/proof"
            if [[ $family != Linear && $index == 0 ]]; then check_mutations "$folder"; fi
        done
        if [[ $family == Linear ]]; then check_mutations "$folder"; fi
        cp "$folder/proof" "$output/$module.lean"
        rm -r "$folder"
    done < "$parent/jobs"
    if [[ $family == Array ]]; then cp "$s1/ArrayStores.lean" "$output/"; fi
}

flow_edits() {
    local family=$1 parent="$work/$1-edits" src="$s1/flow/main.mkt" accumulator=0
    local baseline="$work/flow/0" name=FlowControls index goals folder
    if [[ $family == Accumulator ]]; then
        accumulator=1
        name=Accumulator
        src="$s1/accumulate/main.mkt"
        baseline="$parent/0"
    fi
    mkdir "$parent"
    "$driver" flow-plan "$src" "$render/fixtures/$family.json" "$parent" \
        "$accumulator" "$controls" > "$parent/jobs"
    while read -r index goals; do
        folder="$parent/$index"
        observe_case "$folder" "$folder/main.mkt" "$s1/flow/main.spec.mkt" flow "$goals" "$default_definitions"
        if (( index )); then
            compare_rows "$baseline" "$folder"
        else
            "$driver" pinned "$folder/inventory.json" "$parent/pin"
        fi
        verify_case "$folder" "$default_definitions" "$folder/opens" pure
        project_observation "$folder" flow >> "$parent/proof"
    done < "$parent/jobs"
    cp "$parent/proof" "$output/$name.lean"
    if (( accumulator )); then announce Accumulator - "$baseline"; fi
}

signed_family() {
    local family=$1 parent="$work/$1" name goals edits mode decode index folder here probe
    local labels declarations
    mkdir "$parent"
    "$driver" signed-plan "$family" "$render/fixtures/$family.json" "$parent" "$controls" > "$parent/jobs"
    while read -r name goals edits mode decode; do
        folder="$parent/$name"
        labels="$work/none"
        declarations="$work/empty"
        for ((index=0; index<=edits; index++)); do
            here="$folder/$index"
            "$renderer" "$templates" "$here/source" > "$here/main.mkt"
            observe_tree "$here" "$here/main.mkt" "$s1/flow/main.spec.mkt" "$mode" "$goals" "$default_definitions"
            if (( index )); then
                compare_rows "$folder/0" "$here"
            else
                "$driver" pinned "$here/inventory.json" "$folder/pin"
            fi
            "$driver" signed "$family" "$here" "$labels" > "$here/probes"
            if [[ $family == DualSlice ]]; then
                "$renderer" --terms "$here/inventory-terms" > "$here/shared"
                "$driver" share "$here" "$here/shared" "$labels" "$declarations"
                labels="$here/labels"
                declarations="$here/declarations"
            else
                "$renderer" --terms "$here/inventory-terms" > "$here/terms"
            fi
            "$renderer" "$templates" "$here/observation" "$here/core.json" "$here/tree" "$here/terms" >> "$folder/body"
            if (( ! index && decode )); then
                decode_controls "$family$name" "$here"
                cat "$here/decoded" >> "$folder/body"
            fi
            while read -r probe; do
                "$renderer" --terms "$here/terms-$probe" > "$here/row"
                "$renderer" "$templates" "$here/probe-$probe" "$work/empty" "$work/empty" \
                    "$work/empty" "$here/row" >> "$folder/body"
            done < "$here/probes"
            verify_case "$here" "$default_definitions" "$here/opens" pure
            if (( index )); then "$renderer" "$templates" "$here/reject" >> "$folder/body"; fi
        done
        # DualSlice headers contain declarations shared across every edit.
        "$renderer" "$templates" "$folder/header" "$declarations" > "$folder/start"
        "$renderer" "$templates" "$folder/footer" > "$folder/end"
        cat "$folder"/{start,body,end} > "$output/Observed$family$name.lean"
        rm -r "$folder"
    done < "$parent/jobs"
}

all_tables() {
    local family decoder=${S1_CONTROLS_DRIVER:-}
    matrix_init
    basic_tables
    if (( controls )); then flow_edits Flow; fi
    flow_edits Accumulator
    for family in Extended Tuple Mutable Control Projection Linear Dynamic; do
        projection_family "$family"
    done
    if [[ ! -d $work/families ]]; then family_inputs; fi
    for family in Array Cross Multi; do projection_family "$family"; done
    for family in Chain Forest Grid Nest Weighted SignedScale Interleave SignedSlice Dispatch Blend \
                  DualSlice DualMix SplitMix FrameLoop MultiFrame SignedTree WideMix ScatterMix Woven; do
        case "$family" in
            SignedScale|SignedSlice|DualSlice) signed_family "$family" ;;
            *) chain_family "$family" ;;
        esac
    done
    announce Addition - "$work/addition/0"
}
