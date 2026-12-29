# The nested-loan observer checks Core and Ukehi bytes independently of
# s1_production. Hand it the canonical inventory for each original source.
loans_init() {
    nested="$s1/nested_loan"
    model="$nested/observer"
    templates="$model/templates"
    audit="$model/audit.json"
    pins="$model/pins.json"
    regions="$model/regions.json"
    definitions="$nested/Definitions.lean.inc"
    loans=${S1_LOAN_OBSERVER:-}
    if [[ ! $loans ]]; then
        mkdir "$work/loans"
        sh "$model/build.sh" "$work/loans" "$KAMOTSU"
        loans="$work/loans/target/debug/s1_loans"
    fi
    mkdir "$work/observations"
    : > "$work/blank.spec.mkt"
}

loan_observer() {
    observer=${S1_PRODUCTION_OBSERVER:-}
    if [[ ! $observer ]]; then
        observer="$work/observe"
        compile_observer "$s1/production.rs" "$observer" "$root" "$release" production
    fi
}

loan_source() {
    "$loans" source "$1" "$nested/main.mkt" "$nested/dispatch.mkt.inc" "$nested/series.mkt.inc"
}

loan_observe() {
    local folder=$1 source=$2 count=$3 expected=$4
    observe_case "$folder" "$source" "$work/blank.spec.mkt" aggregate "$count" "$expected"
    "$driver" canonical "$folder/inventory.json" > "$folder/inventory"
}

loan_coverage() {
    local source=$1 reject=$2 folder=$3 pkg="$3/coverage" cold_jobs=1
    mkdir -p "$pkg/src"
    cp "$s1/fixture/Kamotsu.toml" "$pkg/"
    cp "$source" "$pkg/src/main.mkt"
    : > "$pkg/src/main.spec.mkt"
    cold_run "$pkg" "$pkg/log" proof-coverage
    [[ $status == "$reject" ]] || { echo "unexpected coverage exit $status" >&2; return 1; }
    "$driver" loan-coverage "$pkg/log" "$reject" > "$folder/rows"
}

nested_case() {
    local key=$1 count=$2 item="$work/observations/$1" link="$work/blank.spec.mkt"
    if [[ $scope == program ]]; then link="$templates/linked.lean.in"; fi
    loan_source "$key" > "$work/source"
    loan_observe "$item" "$work/source" "$count" "$definitions"
    "$loans" claims "$key" "$pins" "$item/core.json" "$item/inventory" \
        "$definitions" "$prelude" > "$item/claims"
    "$driver" loan-log - "$key" "$item/core.json" "$item/inventory"
    if (( verify )); then
        loan_coverage "$work/source" 0 "$item"
        "$loans" coverage "$key" "$pins" "$item/inventory" "$item/rows" > "$item/replayed"
        verify_release "$item" "$definitions" "$work/$key.opens" pure
    fi
    "$loans" fixture "$key" "$item/core.json" "$templates/fixture.lean.in" "$link" > "$item/witness"
}

region_case() {
    local key=$1 variant=$2 name=$3 count=$4 item="$work/observations/$1"
    "$loans" region-source "$key" "$s1/loan/main.mkt" > "$work/source"
    loan_observe "$item" "$work/source" "$count" "$default_definitions"
    "$loans" region-claims "$key" "$regions" "$item/inventory" "$item/core.json" > "$item/claims"
    "$loans" region-witness "$key" "$regions" "$item/inventory" "$item/core.json" \
        "$templates/region.lean.in" "$templates/region$name.lean.in" > "$item/witness"
    "$driver" loan-log "$variant" "$name" "$item/core.json" "$item/inventory"
    if (( verify )); then
        if [[ $name == Baseline ]]; then
            loan_coverage "$work/source" 0 "$item"
            "$loans" region-profile "$key" "$regions" "$item/inventory" "$item/rows" > "$item/selected"
            "$driver" loan-profile "$item/selected"
        fi
        verify_release "$item" "$default_definitions" "$work/$key.opens" pure
    fi
}

nested_observations() {
    local key variant name count observed=NestedLoanObserved claims=NestedLoanClaims
    "$driver" loan-plan "$scope" "$audit" "$s1/render/fixtures/Replay.json" "$pins" \
        "$regions" "$work" > "$work/summary"
    while read -r key variant name count; do
        if [[ $scope == regions ]]; then
            region_case "$key" "$variant" "$name" "$count"
        else
            nested_case "$key" "$count"
        fi
    done < "$work/cases"
    if (( verify )) && [[ $scope != regions ]]; then
        loan_source Wrong > "$work/source"
        loan_coverage "$work/source" 1 "$work/Wrong"
        "$loans" reject Wrong "$work/Wrong/rows"
        echo 'Rejected both attempts to pass ranges as fixed arrays (E0654)'
    fi
    case "$scope" in
        program) observed=NestedLoanProgramObserved ;;
        regions) observed=LoanObserved; claims=LoanClaims ;;
    esac
    "$driver" loan-module "$scope" 0 "$audit" "$work/observations" "$templates" "$definitions" \
        > "$directory/$observed.lean"
    "$driver" loan-module "$scope" 1 "$audit" "$work/observations" "$templates" "$definitions" \
        > "$directory/$claims.lean"
}

nested_replay() {
    prepare_modules
    if [[ $scope == program ]]; then stage_modules "$work/bridges"; fi
    replay_group "$work/generated" 1
    cp "$work/Audit.lean" "$directory/"
    replay Audit
    cat "$work/summary"
}
