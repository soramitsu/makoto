#!/usr/bin/env bash
# Process adapter shared by the aggregate and mixed-counter proof groups.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$here/../../../.." && pwd -P)
cases=$here/loan_cases
pkg=$root/formal/native/s1_package
stage=${1:-}
case $stage in aggregate|counter|counter_goals|unified) shift ;; *) exit 2 ;; esac
usage() {
    echo "Usage: bash $stage.sh --bundle DIR --parent DIR --loans DIR --boxes DIR"
    echo "  --agreement DIR --integrated DIR --dispatch DIR"
    if [[ $stage != aggregate ]]; then echo "  --recognized DIR --aggregates DIR"; fi
    if [[ $stage == counter_goals || $stage == unified ]]; then echo "  --counters DIR"; fi
    if [[ $stage == unified ]]; then echo "  --goals DIR [--matrices DIR]"; fi
    echo "  [--jobs 1|2] (--archive DIR | --work NEW_DIR [--checked DIR]...)"
}
bad() { usage >&2; exit 2; }
bundle='' parent='' loans='' boxes='' agreement='' integrated='' dispatch=''
recognized='' aggregates='' sources='' folders='' counters='' goals='' matrices='' archive='' tree='' jobs=1
checked=()
while (( $# )); do
    case "$1" in
        -h|--help) usage; exit 0 ;;
        --*=*) arg=$1; shift; set -- "${arg%%=*}" "${arg#*=}" "$@" ;;
    esac
    [[ $# -ge 2 && $2 && $2 != --* ]] || bad
    case "$1" in
        --bundle) bundle=$2 ;;
        --parent) parent=$2 ;;
        --loans) loans=$2 ;;
        --boxes) boxes=$2 ;;
        --agreement) agreement=$2 ;;
        --integrated) integrated=$2 ;;
        --dispatch) dispatch=$2 ;;
        --recognized) [[ $stage != aggregate ]] || bad; recognized=$2 ;;
        --aggregates) [[ $stage != aggregate ]] || bad; aggregates=$2 ;;
        --export-sources) [[ $stage == aggregate ]] || bad; sources=$2 ;;
        --export-folders) [[ $stage == aggregate ]] || bad; folders=$2 ;;
        --counters) [[ $stage == counter_goals || $stage == unified ]] || bad; counters=$2 ;;
        --goals) [[ $stage == unified ]] || bad; goals=$2 ;;
        --matrices) [[ $stage == unified ]] || bad; matrices=$2 ;;
        --jobs) [[ $2 = 1 || $2 = 2 ]] || bad; jobs=$2 ;;
        --checked) checked+=("$2") ;;
        --archive) archive=$2 ;;
        --work) tree=$2 ;;
        *) bad ;;
    esac
    shift 2
done
[[ $bundle && $parent && $loans && $boxes && $agreement && $integrated && $dispatch &&
    ( $stage == aggregate || ( $recognized && $aggregates ) ) &&
    ( $stage == aggregate || $stage == counter || $counters ) && ( $stage != unified || $goals ) ]] || bad
[[ $archive || ( ! $sources && ! $folders ) ]] || bad
for output in "$sources" "$folders"; do [[ ! $output || ( ! -e $output && ! -L $output ) ]] || bad; done
[[ ( $archive && ! $tree ) || ( $tree && ! $archive ) ]] || bad
if [[ $archive ]]; then
    (( ${#checked[@]} == 0 )) || { echo 'Archive comparison uses no Lean objects' >&2; exit 1; }
    [[ -f $archive/report.json ]] || { echo 'Missing archived report' >&2; exit 1; }
else
    [[ ! -e $tree && ! -L $tree ]] || { echo 'Use a fresh directory' >&2; exit 1; }
fi

work=$(mktemp -d "${TMPDIR:-/tmp}/mixed-counter.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
bundle=$(cd "$bundle" && pwd -P)
dispatch=$(cd "$dispatch" && pwd -P)
if [[ $recognized ]]; then recognized=$(cd "$recognized" && pwd -P); fi
build() { sh "$here/service_build.sh" "$1" "$work/build-$1"; }
S1_PACKAGE=${S1_PACKAGE:-$(build s1_package)}
S1_COUNTER=${S1_COUNTER:-$(build s1_counter)}
S1_COUNTER_PROOF=${S1_COUNTER_PROOF:-$(build s1_counter_proof)}
if [[ ! ${S1_LOAN_DRIVER:-} ]]; then
    sh "$cases/build.sh" "$work/loan"
    S1_LOAN_DRIVER=$work/loan/target/debug/s1_loan_cases
fi
export S1_PACKAGE S1_COUNTER S1_COUNTER_PROOF S1_LOAN_DRIVER
if [[ $stage == unified ]]; then
    goals=$(cd "$goals" && pwd -P)
    matrices=${matrices:-$(dirname "$goals")/core-matrices}
fi
if [[ $stage == counter_goals || $stage == unified ]]; then
    S1_CALLS=${S1_CALLS:-$(build s1_calls)}
    S1_COUNTER_MATRIX=${S1_COUNTER_MATRIX:-$(build s1_counter_matrix)}
    export S1_CALLS S1_COUNTER_MATRIX
fi
historical() {
    local rel=formal/lean/audit/S1/$2
    if [[ ${S1_HISTORICAL_SOURCE:-} ]]; then
        [[ -f $S1_HISTORICAL_SOURCE/$rel && ! -L $S1_HISTORICAL_SOURCE/$rel ]] || return 1
        cp "$S1_HISTORICAL_SOURCE/$rel" "$1/$2"
    else
        git -C "$root" --no-replace-objects show \
            "75826d8bebaf4d58fb26e4975809433e58be82864cdcf63fac33b1cf3953cb5f:$rel" >"$1/$2"
    fi
}

pool() {
    local dir=$1
    bash "$here/combined.sh" --bundle "$bundle" --parent "$parent" \
        --loans "$loans" --boxes "$boxes" --agreement "$agreement" --archive "$integrated" \
        --dispatch "$dispatch" --export-aggregate "$dir/earlier" >/dev/null
    bash "$here/loan_lengths.sh" --bundle "$bundle/ownership" --artifacts "$dispatch" \
        --forward --check-report "$dispatch/forward/report.json" --export-sources "$dir/forward" >/dev/null
    "$S1_COUNTER_PROOF" merge "$dir/earlier/combined" "$dir/forward" >"$dir/pool"
    cp "$dir/earlier/folders" "$dir/folders"
}
group() {
    local scope=$1 prior=$2 dir=$3 previous=$4
    local plan=$cases/$scope.json
    mkdir "$dir"
    "$S1_COUNTER_PROOF" assemble "$plan" "$here" "$prior" "$dir" >"$dir/all"
    "$S1_PACKAGE" closure "$dir/all" "$dir/roots" >"$dir/closure"
    "$S1_COUNTER_PROOF" partition "$dir" >"$dir/counts"
    "$S1_PACKAGE" digests "$dir/prior" >"$dir/imports"
    "$S1_PACKAGE" digests "$dir/proof" >"$dir/proof-digests"
    "$S1_LOAN_DRIVER" "$scope" "$plan" "$cases/Audit.lean.in" >"$dir/audit"
    "$S1_LOAN_DRIVER" walk "$plan" "$cases/Receipt.lean.in" >"$dir/scan"
    if [[ $scope == aggregate ]]; then
        cp "$here/AggregateVM.lean" "$here/AggregateCensusVM.lean" "$dir/"
        "$S1_PACKAGE" imports "$dir/AggregateVM.lean" >"$dir/vm-imports"
        "$S1_PACKAGE" imports "$dir/AggregateCensusVM.lean" >>"$dir/vm-imports"
        "$S1_COUNTER" samples "$dispatch" >"$dir/production"
        cp "$dir/../folders" "$dir/"
        "$S1_COUNTER_PROOF" folders "$dir/folders" >"$dir/paths"
        "$S1_COUNTER_PROOF" aggregate "$dir" "$cases" >"$dir/inputs"
        "$S1_COUNTER_PROOF" merge "$dir/prior" "$dir/proof" >"$dir/selected"
        return
    elif [[ $scope == counter ]]; then
        cp "$here/CounterVM.lean" "$dir/"
        historical "$dir" counter_inputs.py
        "$S1_COUNTER" capture "$dispatch" "$recognized" >"$dir/capture.json"
    elif [[ $scope == unified ]]; then
        cp "$here/UnifiedVM.lean" "$dir/"
        bash "$here/counter_matrices.sh" --sources --audit "$dir/matrix-audit" >"$dir/matrix-sources"
        "$S1_COUNTER_PROOF" unified "$cases" "$dir" "$aggregates" "$here/counter_matrices.json" "$matrices" >"$dir/inputs"
        return
    else
        cp "$here/CounterGoalEmit.lean" "$here/CounterGoalReplay.lean" "$dir/"
        historical "$dir" counter_matrices.py
        historical "$dir" counter_matrix_syntax.py
    fi
    "$S1_COUNTER_PROOF" "$scope" "$dir" "$cases/$previous.json" >"$dir/inputs"
}
projection() {
    local dir=$1
    mkdir "$dir"
    pool "$dir"
    group aggregate "$dir/pool" "$dir/aggregate" ''
    if [[ $stage == aggregate ]]; then return; fi
    "$S1_COUNTER_PROOF" verify "$cases/aggregate.json" "$dir/aggregate" "$aggregates/report.json" >/dev/null
    group counter "$dir/aggregate/selected" "$dir/counter" aggregate
    if [[ $stage != counter ]]; then
        "$S1_COUNTER_PROOF" verify "$cases/counter.json" "$dir/counter" "$counters/report.json" >/dev/null
        group counter_goals "$dir/counter/all" "$dir/counter_goals" counter
    fi
    if [[ $stage == unified ]]; then
        compare "$dir" "$goals/generated"
        cmp "$dir/counter_goals/original/CounterOriginal.lean" "$goals/CounterOriginal.lean"
        "$S1_COUNTER_PROOF" verify "$cases/counter_goals.json" "$dir/counter_goals" "$goals/report.json" >/dev/null
        group unified "$dir/counter_goals/all" "$dir/unified" counter_goals
        cp "$dir/folders" "$dir/unified/"
        "$S1_COUNTER_PROOF" folders "$dir/folders" >"$dir/unified/paths"
    fi
}
compare() {
    local dir=$1 generated=$2 name
    local job=$dir/counter_goals/original
    mkdir "$job"
    for name in combined nested release; do
        "$S1_COUNTER_MATRIX" inventory "$generated/$name/inventory.json" >"$dir/counter/$name.json"
    done
    "$S1_COUNTER_PROOF" compare "$dispatch" "$generated" "$dir/counter" "$job" >"$job/data"
    printf '%s' CounterOriginal >"$job/root"
    "$S1_CALLS" theorems "$job/root" "$job/root" "$job/targets" >"$job/audit"
}

projection "$work/first"
job=$work/first/$stage
plan=$cases/$stage.json
read -r parents modules <"$job/counts" || [[ $parents && $modules ]]
if [[ $stage == counter_goals ]]; then modules=$((modules+1)); fi
if [[ $stage == aggregate ]]; then
    echo "$parents parent modules and $modules new modules."
elif [[ $stage == unified ]]; then
    echo "$parents parents and $modules replayed modules."
else
    echo "$parents parents and $modules new modules."
fi
matched='Matched 37 packages, 114 declarations, 273 receipts, 245 payloads and 148 edits.'
if [[ $archive ]]; then
    if [[ $stage == counter_goals ]]; then
        compare "$work/first" "$archive/generated"
        cmp "$job/original/CounterOriginal.lean" "$archive/CounterOriginal.lean"
    fi
    "$S1_COUNTER_PROOF" verify "$plan" "$job" "$archive/report.json" >/dev/null
    if [[ $stage == aggregate ]]; then
        if [[ $sources ]]; then (set -C; cat "$job/selected" >"$sources"); fi
        if [[ $folders ]]; then (set -C; cat "$job/folders" >"$folders"); fi
        echo 'Matched 34 accepted packages, 193 receipts and 3 exclusions. No Lean execution.'
    elif [[ $stage == unified ]]; then
        echo "$matched"
        echo 'Archive comparison only. No Lean execution.'
    elif [[ $stage == counter_goals ]]; then
        echo 'Matched 80 ordered rule-2 statements, signed matrices and original proofs. No Lean execution.'
    else
        echo 'Matched three mixed releases and 80 observed receipts. No Lean execution.'
    fi
    exit 0
fi

mkdir -p "$(dirname "$tree")"
mkdir "$tree"
tree=$(cd "$tree" && pwd -P)
logs=$work/logs
mkdir "$logs"
source "$here/proof_replay.sh"
replay "$job/prior" parents
replay "$job/proof" replay
execute --stdin <"$job/audit" | tee "$logs/assumptions"
if [[ $stage == unified ]]; then
    execute --stdin <"$job/matrix-audit" | tee -a "$logs/assumptions"
fi
execute --stdin <"$job/scan" | tee "$logs/dependencies"
prelude=$bundle/mixed/Count/Prelude.lean
paths=("$dispatch/combined" "$dispatch/nested" "$dispatch/canonical/release")
if [[ $stage == aggregate ]]; then
    cp "$job/AggregateVM.lean" "$job/AggregateCensusVM.lean" "$tree/"
    mkdir "$tree/compare"
    "$S1_COUNTER_PROOF" samples "$job" "$tree/compare" >"$job/samples"
    releases=()
    while IFS= read -r release; do releases+=("$release"); done <"$job/samples"
    execute --run AggregateVM.lean "$prelude" "$tree/compare" "${releases[@]}" | tee "$logs/controls"
    "$S1_COUNTER_PROOF" complete "$job" "$tree/compare" >"$job/observed"
    cmp "$job/samples" "$job/observed"
    releases=()
    while IFS= read -r release; do releases+=("$release"); done <"$job/paths"
    execute --run AggregateCensusVM.lean "$prelude" "${releases[@]}" >"$logs/observations"
elif [[ $stage == unified ]]; then
    cp "$job/UnifiedVM.lean" "$tree/"
    releases=()
    while IFS= read -r release; do releases+=("$release"); done <"$job/paths"
    execute --run UnifiedVM.lean "$prelude" "${releases[@]}" >"$logs/controls"
elif [[ $stage == counter_goals ]]; then
    cp "$job/CounterGoalEmit.lean" "$job/CounterGoalReplay.lean" "$tree/"
    execute --run CounterGoalEmit.lean "$prelude" "$tree/generated" "${paths[@]}" | tee "$logs/goals"
    compare "$work/first" "$tree/generated"
    replay "$job/original/module" extra
    execute --stdin <"$job/original/audit" | tee -a "$logs/assumptions"
    "$S1_COUNTER" write "$job/original/checks" "$tree/controls"
    vm=CounterGoalReplay.lean
else
    cp "$job/CounterVM.lean" "$tree/"
    "$S1_COUNTER_PROOF" files "$job/capture.json" >"$job/files"
    "$S1_COUNTER" write "$job/files" "$tree/controls"
    vm=CounterVM.lean
fi
if [[ $stage == counter || $stage == counter_goals ]]; then
    execute --run "$vm" "$prelude" "$tree/controls" "${paths[@]}" | tee "$logs/controls"
fi
projection "$work/last"
last=$work/last/$stage
cmp "$last/inputs" "$job/inputs"
if [[ $stage == unified || $stage == aggregate ]]; then cmp "$last/folders" "$job/folders"; fi
if [[ $stage == counter_goals ]]; then
    compare "$work/last" "$tree/generated"
    for file in data CounterOriginal.lean audit; do cmp "$last/original/$file" "$job/original/$file"; done
fi
"$S1_COUNTER_PROOF" body "$plan" "$job" "$logs" >"$work/body"
if [[ $stage == unified ]]; then echo "$matched"; fi
"$S1_PACKAGE" encode "$work/body" >"$tree/report.json"
"$S1_COUNTER_PROOF" verify "$plan" "$job" "$tree/report.json"
echo
