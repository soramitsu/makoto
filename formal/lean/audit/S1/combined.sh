#!/usr/bin/env bash
# Host for the four ownership proof groups and the remaining census.
# Makoto selects all sources, builds the VM arguments and checks reports.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$here/../../../.." && pwd -P)
cases=$here/loan_cases
pkg=$root/formal/native/s1_package
source "$here/proof_replay.sh"

usage() {
    echo "Usage: bash combined.sh --bundle DIR [--jobs 1|2]"
    echo "  --stage loans|boxes|agreement|combined --parent DIR [--loans DIR --boxes DIR --agreement DIR]"
    echo "  (--archive DIR [--dispatch DIR --export-aggregate NEW_DIR] | --work NEW_DIR [--releases DIR] [--checked DIR]...)"
    echo "  --stage census --dispatch DIR (--archive DIR | --out FILE --checked DIR)"
}
bad() { usage >&2; exit 2; }
stage=combined jobs=1
bundle='' parent='' loans='' boxes='' agreement='' dispatch='' releases=''
archive='' tree='' out='' output=''
checked=()
while (( $# )); do
    case $1 in --help|-h) usage; exit 0 ;; esac
    [[ $# -ge 2 && $2 && $2 != --* ]] || bad
    case $1 in
        --stage) stage=$2 ;;
        --bundle) bundle=$2 ;;
        --parent) parent=$2 ;;
        --loans) loans=$2 ;;
        --boxes) boxes=$2 ;;
        --agreement) agreement=$2 ;;
        --dispatch) dispatch=$2 ;;
        --checked) checked+=("$2") ;;
        --jobs) [[ $2 == 1 || $2 == 2 ]] || bad; jobs=$2 ;;
        --releases) releases=$2 ;;
        --archive) archive=$2 ;;
        --work) tree=$2 ;;
        --out) out=$2 ;;
        --export-aggregate) output=$2 ;;
        *) bad ;;
    esac
    shift 2
done
[[ $bundle ]] || bad
case $stage in
    loans) ;;
    boxes) [[ $loans ]] || bad ;;
    agreement) [[ $loans && $boxes ]] || bad ;;
    combined) [[ $loans && $boxes && $agreement ]] || bad ;;
    census) [[ $dispatch && ! $tree && ! $releases && ! $output ]] || bad ;;
    *) bad ;;
esac
if [[ $archive ]]; then
    [[ ! $tree && ! $out && ! $releases ]] || bad
    (( ${#checked[@]} == 0 )) || { echo 'Archive comparison takes no objects' >&2; exit 1; }
elif [[ $stage == census ]]; then
    [[ $out ]] && (( ${#checked[@]} == 1 )) || { echo 'Supply one --checked tree and --out' >&2; exit 1; }
else
    [[ $tree && ! $out ]] || bad
    [[ ! -e $tree && ! -L $tree ]] || { echo 'Use a fresh directory' >&2; exit 1; }
    if [[ $stage == agreement ]]; then
        [[ ! $releases ]] || { echo 'Use the OpenBoxes releases' >&2; exit 1; }
    else
        [[ $releases ]] || { echo 'Supply --releases' >&2; exit 1; }
    fi
fi
if [[ $stage != census ]]; then
    [[ $parent && ( ( ! $dispatch && ! $output ) || ( $output && $dispatch && $archive && $stage == combined ) ) ]] || bad
    [[ ! $output || ( ! -e $output && ! -L $output ) ]] || bad
    [[ ! $archive || -f $archive/report.json ]] || { echo 'Missing archive report' >&2; exit 1; }
fi

work=$(mktemp -d "${TMPDIR:-/tmp}/s1-combined.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
bundle=$(cd "$bundle" && pwd -P)
if [[ $dispatch ]]; then dispatch=$(cd "$dispatch" && pwd -P); fi
prelude=$bundle/mixed/Count/Prelude.lean
build() { sh "$here/service_build.sh" "$1" "$work/build-$1"; }
S1_PACKAGE=${S1_PACKAGE:-$(build s1_package)}
S1_COUNTER_PROOF=${S1_COUNTER_PROOF:-$(build s1_counter_proof)}
if [[ ! ${S1_LOAN_DRIVER:-} ]]; then
    sh "$cases/build.sh" "$work/loan"
    S1_LOAN_DRIVER=$work/loan/target/debug/s1_loan_cases
fi
if [[ ! ${S1_OPEN_DRIVER:-} ]]; then
    mkdir "$work/open"
    sh "$here/open_cases/build.sh" "$work/open"
    S1_OPEN_DRIVER=$work/open/target/debug/s1_open_cases
fi
export S1_PACKAGE S1_COUNTER_PROOF S1_OPEN_DRIVER S1_LOAN_DRIVER

# Read one package, directory, count and its exact receipt list at a time.
vms() {
    local commands=$1 script=$2 logs=$3 n=0 key dir count file i
    local files=()
    while IFS= read -r key; do
        IFS= read -r dir
        IFS= read -r count
        files=()
        for ((i=0; i<count; i++)); do IFS= read -r file; files+=("$file"); done
        execute --run "$script" "$dir" "$prelude" "${files[@]}" >"$logs/vm-$n" </dev/null ||
            { cat "$logs/vm-$n" >&2; return 1; }
        echo "$key $(cat "$logs/vm-$n")"
        n=$((n+1))
    done <"$commands"
}

# Release trees may contain compiler-created directory symlinks. Match
# regular source packets without recursing into linked subtrees.
packages() (
    cd "$1"
    find . -name core.json -print0 | while IFS= read -r -d '' file; do
        dir=${file%/*}
        if [[ -f $file && -f $dir/arith.ofuda && -d $dir/arith.evidence ]]; then
            printf '%s\0' "${dir#./}"
        fi
    done
)

census_inputs() {
    local dir=$1 plan=$cases/census.json
    mkdir "$dir"
    packages "$bundle/mixed/fixtures" >"$dir/fixtures"
    packages "$dispatch" >"$dir/dispatch"
    "$S1_COUNTER_PROOF" census "$plan" "$dir" "$bundle/mixed/fixtures" "$dispatch" >"$dir/commands"
    "$S1_LOAN_DRIVER" census "$plan" "$dir/listing" >"$dir/rows"
    bash "$here/open_cases/host.sh" prior-controls combined >"$dir/controls"
    cp "$here/CombinedCensusVM.lean" "$dir/vm"
    cp "$prelude" "$dir/prelude"
    "$S1_COUNTER_PROOF" census_report "$dir" >"$dir/raw"
    "$S1_PACKAGE" encode "$dir/raw" >"$dir/expected"
}

: >"$work/empty"
if [[ $stage == census ]]; then
    job=$work/first
    census_inputs "$job"
    if [[ $archive ]]; then
        "$S1_LOAN_DRIVER" census_archive "$cases/census.json" "$job/expected" \
            "$archive/census.json" "$archive/controls.log" >/dev/null
        echo 'Matched 3 additional scalar releases and 8 exclusions. No Lean execution.'
    else
        tree=$(cd "${checked[0]}" && pwd -P)
        "$S1_COUNTER_PROOF" parent "$cases/open_combined.json" "$tree" >/dev/null
        vms "$job/commands" "$here/CombinedCensusVM.lean" "$job"
        "$S1_COUNTER_PROOF" census_replay "$job" >"$job/verified"
        cmp "$job/verified" "$job/raw"
        census_inputs "$work/after"
        "$S1_LOAN_DRIVER" census_record "$cases/census.json" "$job/expected" \
            "$work/after/expected" "$work/empty" >/dev/null
        cp "$work/after/expected" "$out"
        shasum -a 256 "$out" | cut -d' ' -f1
    fi
    exit 0
fi

parent=$(cd "$parent" && pwd -P)
if [[ $stage != loans ]]; then loans=$(cd "$loans" && pwd -P); fi
if [[ $stage == agreement || $stage == combined ]]; then boxes=$(cd "$boxes" && pwd -P); fi
if [[ $stage == combined ]]; then agreement=$(cd "$agreement" && pwd -P); fi
if [[ $stage == agreement ]]; then releases=$boxes/releases
elif [[ $archive ]]; then releases=$archive/releases
fi
releases=$(cd "$releases" && pwd -P)

projection() {
    local base=$1 previous=open_core current sample rel prior report
    mkdir "$base" "$base/mutable"
    bash "$here/open_core.sh" --bundle "$bundle" --archive "$parent" --export-sources "$base/open" >/dev/null
    printf 'MutRelease\n' >"$base/roots"
    "$S1_PACKAGE" collect "$base/roots" "$here" "$base/mutable" >"$base/list"
    "$S1_COUNTER_PROOF" mutable_sources "$base/mutable" "$base/list" >"$base/static"
    "$S1_COUNTER_PROOF" merge "$base/open" "$base/static" >"$base/pool"
    prior=$base/pool
    for current in loans boxes agreement combined; do
        case $current in
            loans) tag=open_loans; module=OpenLoans; sample=entry; report=$loans ;;
            boxes) tag=open_boxes; module=OpenBoxes; sample=split; report=$boxes ;;
            agreement) tag=agreement; module=BoxAgreement; sample=''; report=$agreement ;;
            combined) tag=open_combined; module=Combined; sample=pass; report='' ;;
        esac
        if [[ $current == agreement ]]; then rel=$boxes/releases
        elif [[ $stage == "$current" ]]; then rel=$releases
        else rel=$report/releases
        fi
        plan=$cases/$tag.json
        job=$base/$current
        mkdir "$job"
        if [[ $sample ]]; then
            cp "$prelude" "$job/prelude"
            bash "$here/open_cases/host.sh" inventory "$current" "$rel" >"$job/releases"
            bash "$here/open_cases/host.sh" sample "$current" "$rel/$sample" "$prelude" >"$job/generated"
            bash "$here/open_cases/host.sh" producers "$current" >"$job/producers"
        else
            printf '{}' >"$job/generated"
        fi
        if [[ $current == loans ]]; then "$S1_OPEN_DRIVER" action tools >"$job/tools"; fi
        cp "$here/${module}VM.lean" "$job/vm"
        "$S1_PACKAGE" imports "$job/vm" >"$job/vm-imports"
        "$S1_COUNTER_PROOF" listing "$plan" "$job" "$here/open_cases/plans.json" \
            "$bundle" "${loans:-.}" "${boxes:-.}" "$rel" >"$job/commands"
        "$S1_COUNTER_PROOF" assemble "$plan" "$here" "$prior" "$job" >"$job/all"
        "$S1_PACKAGE" closure "$job/all" "$job/roots" >"$job/closure"
        "$S1_COUNTER_PROOF" partition "$job" >"$job/counts"
        "$S1_PACKAGE" digests "$job/prior" >"$job/imports"
        "$S1_PACKAGE" digests "$job/proof" >"$job/proof-digests"
        "$S1_LOAN_DRIVER" "$tag" "$plan" "$cases/Audit.lean.in" >"$job/audit"
        "$S1_LOAN_DRIVER" walk "$plan" "$cases/Receipt.lean.in" >"$job/scan"
        "$S1_COUNTER_PROOF" ownership "$plan" "$job" "$cases/$previous.json" >"$job/inputs"
        if [[ $current == "$stage" ]]; then return; fi
        "$S1_LOAN_DRIVER" archive "$plan" "$job/inputs" "$report/report.json" >/dev/null
        "$S1_COUNTER_PROOF" merge "$job/prior" "$job/proof" >"$job/selected"
        prior=$job/selected
        previous=$tag
    done
}

projection "$work/first"
read -r parents modules <"$job/counts" || [[ $parents && $modules ]]
if [[ $stage == boxes ]]; then
    echo "$parents parents and $modules modules to rebuild including 8 linear imports."
else
    echo "$parents parents and $modules new modules."
fi
if [[ $archive ]]; then
    "$S1_LOAN_DRIVER" archive "$plan" "$job/inputs" "$archive/report.json" >/dev/null
    if [[ $output ]]; then
        census_inputs "$work/census"
        "$S1_LOAN_DRIVER" census_record "$cases/census.json" "$work/census/expected" \
            "$archive/census.json" "$work/empty" >/dev/null
        mkdir "$output"
        "$S1_COUNTER_PROOF" merge "$job/prior" "$job/proof" >"$output/combined"
        "$S1_COUNTER_PROOF" append_folders "$job/folders" "$work/census/folders" >"$output/folders"
    fi
    if [[ $stage == combined ]]; then
        echo 'Matched proof sources, inputs and controls for 26 packages. No Lean execution.'
    else
        echo "Matched $module sources, release bytes, audit and controls. No Lean execution."
    fi
    exit 0
fi

mkdir "$tree"
tree=$(cd "$tree" && pwd -P)
logs=$work/logs
mkdir "$logs"
replay "$job/prior" parents
replay "$job/proof" replay
execute --stdin <"$job/audit" | tee "$logs/assumptions"
execute --stdin <"$job/scan" | tee "$logs/dependencies"
cp "$job/vm" "$tree/${module}VM.lean"
vms "$job/commands" "${module}VM.lean" "$logs"
"$S1_COUNTER_PROOF" ownership_body "$job" "$logs" >"$work/raw"
"$S1_PACKAGE" encode "$work/raw" >"$work/report"
projection "$work/after"
cmp "$work/first/$stage/inputs" "$job/inputs"
"$S1_LOAN_DRIVER" record "$plan" "$job/inputs" "$work/report" >/dev/null
cp "$work/report" "$tree/report.json"
shasum -a 256 "$tree/report.json" | cut -d' ' -f1
"$S1_LOAN_DRIVER" archive "$plan" "$job/inputs" "$tree/report.json" >/dev/null
