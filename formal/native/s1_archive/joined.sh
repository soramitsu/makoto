#!/usr/bin/env bash
# Share proof generation and the dependency scheduler between the mixed
# callees and the two structured entry proofs. Different release policies
# and report contents are checked by s1_archive.
set -euo pipefail
export LC_ALL=C
pkg=$(cd "$(dirname "$0")" && pwd -P)
s1=$(cd "$pkg/../../lean/audit/S1" && pwd -P)
scalar=$pkg/../s1_scalar
scope=$1
shift
case "$scope" in
    mixed)
        group=Mixed tables='Count Guarded Nested' runs='Count Guarded Nested'
        first=CoreVCMixedMachine jobs=3 ;;
    structured)
        group=Structured tables='Branch Loop' runs='Branch Loop Join First Math Else'
        first=CoreVCMixedStructuredTrace jobs=2 ;;
    *) exit 2 ;;
esac
usage() {
    echo "Usage: bash corevc_$scope.sh --bundle DIR [--jobs N] [--tree NEW_DIR]"
    echo '       (--report NEW_FILE | --check-report FILE)'
    if [[ $scope = structured ]]; then
        echo '       [--native-tools DIR]'
    fi
}
bad() { usage >&2; exit 2; }
bundle='' report='' prior='' tools='' tree=''
while (( $# )); do
    case $1 in
        --help|-h) usage; exit 0 ;;
    esac
    [[ $# -ge 2 && $2 && $2 != --* ]] || bad
    case $1 in
        --bundle) bundle=$2 ;;
        --report) report=$2 ;;
        --check-report) prior=$2 ;;
        --native-tools) [[ $scope = structured ]] || bad; tools=$2 ;;
        --tree) tree=$2 ;;
        --jobs) jobs=$2 ;;
        *) bad ;;
    esac
    shift 2
done
[[ $bundle && $jobs =~ ^[1-9][0-9]*$ ]] || bad
[[ ( $report && ! $prior ) || ( $prior && ! $report ) ]] || bad
bundle=$(cd "$bundle" && pwd -P)
if [[ $report ]]; then
    [[ ! -e $report && ! -L $report ]] || { echo 'choose a new report path' >&2; exit 1; }
    [[ $(lean --version) = 'Lean (version 4.30.0,'* ]] || { echo 'requires Lean 4.30.0' >&2; exit 1; }
fi
job=$(mktemp -d "${TMPDIR:-/tmp}/s1-$scope.XXXXXXXX")
job=$(cd "$job" && pwd -P)
trap 'rm -rf "$job"' EXIT
trap 'exit 1' HUP INT TERM
tree=${tree:-$job/checked}
mkdir "$tree"
tree=$(cd "$tree" && pwd -P)
mkdir "$tree/shared"
build() { sh "$s1/service_build.sh" "$1" "$job/build-$1"; }
S1_ARCHIVE=${S1_ARCHIVE:-$(build s1_archive)}
S1_PRODUCTION_DRIVER=${S1_PRODUCTION_DRIVER:-$(build s1_production)}
RECEIPT_IDENTITY=${RECEIPT_IDENTITY:-$(build receipt_identity)}
export S1_PRODUCTION_DRIVER RECEIPT_IDENTITY
prelude=$s1/../../Makoto/Prelude.lean
cp "$s1/production/definitions.lean.in" "$job/definitions"
cp "$s1/CoreVC${group}Exercise.lean" "$job/"
"$S1_ARCHIVE" joined-inputs "$scope" "$job" "$bundle" >"$job/inputs"
for name in $runs; do
    mkdir "$job/$name"
    if [[ $scope = structured ]]; then
        # Some exercises have no per-goal proof module. Their released
        # bytes and source bindings must still pass the independent reader.
        folder=$bundle/$name
        "$S1_PRODUCTION_DRIVER" statements "$folder/inventory.json" "$job/definitions" "$prelude" >"$job/$name/statements"
        "$RECEIPT_IDENTITY" receipt "$folder/arith.ofuda" "$job/$name/statements" "$prelude" "$folder/arith.evidence" >/dev/null
    fi
done
S1_SCALAR=${S1_SCALAR:-$(build s1_scalar)}
S1_CALLS=${S1_CALLS:-$(build s1_calls)}
S1_PACKAGE=${S1_PACKAGE:-$(build s1_package)}
SCALAR_SOURCES=${SCALAR_SOURCES:-$(build scalar_sources)}
KERNEL_CASES=${KERNEL_CASES:-$(build kernel_cases)}
KERNEL_MODEL=${KERNEL_MODEL:-$(build kernel_model)}
if [[ ! ${S1_RENDER_DRIVER:-} ]]; then
    mkdir "$job/render"
    sh "$s1/render/build.sh" "$job/render"
    S1_RENDER_DRIVER=$job/render/target/debug/s1_render
fi
export S1_SCALAR S1_RENDER_DRIVER KERNEL_CASES KERNEL_MODEL SCALAR_SOURCES
for name in $tables; do
    dir=$job/$name
    folder=$bundle/$name
    mkdir "$dir"/{tree,proof,packet,negative} "$tree/$name"
    rejected=$("$S1_ARCHIVE" joined-audit "$name" "$dir" "$pkg/audit")
    "$S1_CALLS" theorems "$dir/imports" "$dir/modules" "$dir/targets" >"$dir/audit.lean"
    source_dir=$bundle
    if [[ $scope = mixed ]]; then
        source_dir=$bundle/fixtures
        cp "$s1/CoreVCMixedCaller.lean" "$dir/tree/"
    fi
    sh "$scalar/direct.sh" "$name" joined "$dir/tree" "$dir/proof" "$folder" >"$dir/counts"
    sh "$scalar/packet.sh" "$name" "$folder" "$dir/packet"
    for module in "$dir/packet/"*.lean; do
        cp "$module" "$dir/tree/CoreVC$group${module##*/}"
    done
    sh "$scalar/packet.sh" "$rejected" "$source_dir/$rejected" "$dir/negative" \
        >"$dir/tree/CoreVC${group}Reject.lean"
    # Only these generated modules are table-local. Collect the shared
    # roots explicitly, including prerequisites used only by the audit.
    for file in "$dir/tree/"*.lean; do
        local_file=${file##*/}
        printf '%s\n' "${local_file%.lean}"
    done >"$dir/scoped"
    cp "$dir/scoped" "$dir/archived"
    printf '%s\n' "$first" CoreVCNativeShortWire audit.NativeProof.RuntimeTrace >"$dir/roots"
    cat "$dir/scoped" >>"$dir/roots"
    "$S1_PACKAGE" layers "$dir/roots" "$s1" "$dir/tree" >"$dir/layers"
done
"$S1_ARCHIVE" attest "$scope" "$job" "$job"
"$S1_ARCHIVE" prepare "$scope" "$job" "$tree" >"$job/sources"
count=$(wc -w <"$job/layers" | tr -d ' ')
if [[ $prior ]]; then
    "$S1_ARCHIVE" validate "$scope" "$job" "$prior" >"$job/rebuilt"
    if [[ $scope = mixed ]]; then
        echo "Checked saved mixed proof ledger for $count modules and three releases."
    else
        echo "Matched $count proof sources and all archived releases without Lean."
    fi
fi
if [[ $tools ]]; then
    # shellcheck source=structured.sh
    source "$pkg/structured.sh"
    structured_rebuild
fi
if [[ ! $report ]]; then exit 0; fi
sh "$pkg/build.sh" "$tree" "$jobs" "$job/layers"
"$S1_ARCHIVE" report "$scope" "$job" "$tree" >"$job/replay"
local_lean() (
    owner=$1
    shift
    cd "$tree/$owner"
    export LEAN_PATH="$tree/$owner:$tree/shared" LEAN_NUM_THREADS=1
    lean -j1 -s131072 -M6500 -DwarningAsError=true "$@"
)
for name in $tables; do
    local_lean "$name" --stdin <"$job/$name/audit.lean" >"$job/$name/audit.log" 2>&1 || {
        tail -c 2400 "$job/$name/audit.log" >&2
        exit 1
    }
    if [[ $scope = mixed ]]; then echo "$name $(cat "$job/$name/audit.log")"; fi
done
for name in $runs; do
    folder=$bundle/$name
    keys=()
    for file in "$folder/arith.evidence/"*; do keys+=("${file##*/}"); done
    args=()
    owner=$name
    if [[ $scope = structured ]]; then
        if [[ $name != Loop ]]; then owner=Branch; fi
        args=("$name")
    fi
    local_lean "$owner" --run "$job/CoreVC${group}Exercise.lean" "${args[@]+"${args[@]}"}" \
        "$folder" "${keys[@]}" >"$job/$name/result" 2>&1 || {
        tail -c 2400 "$job/$name/result" >&2
        exit 1
    }
done
"$S1_ARCHIVE" append "$scope" "$job" "$job/replay" >"$job/result"
"$S1_ARCHIVE" publish "$job/result" "$report"
digest=$(shasum -a 256 <"$job/result")
echo "Replayed $count modules. ${digest%% *}"
