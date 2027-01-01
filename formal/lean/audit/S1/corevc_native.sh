#!/usr/bin/env bash
# Produce and replay direct receipt proofs, or audit an existing local
# proof tree. Makoto validates the binding, cache plan and assumption log.
set -euo pipefail
s1=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$s1/../../../.." && pwd -P)
pkg=$root/formal/native/s1_scalar
render=$s1/render
usage() {
    cat <<'HELP'
usage: bash corevc_native.sh --kamotsu FILE --harness FILE
       [--program distance|loop|rec | --distance] [--lean-mb N]
       [--reuse-imports CHECKED_TREE] [--output NEW_DIRECTORY]
       bash corevc_native.sh --inventory [--kamotsu FILE] [--report NEW_FILE]
       [--checked CHECKED_TREE [--distance]]
--harness      The proof observer built by toolchain/nativeproof/observe/build.sh.
--program      Use short wire replay, with 6500 MB per Lean process by default.
--distance     Use the full eight-goal table or audit the checked distance tree.
--checked      Use trusted local proof output from a previous run.
--reuse-imports  Reuse previously checked prerequisite objects with matching sources.
HELP
}
bad() { usage >&2; exit 2; }
inventory=0 distance=0 program='' compiler='' harness='' output=''
imports='' checked='' report='' memory=''
while (($#)); do
    flag=$1
    shift
    case $flag in
        --help|-h) usage; exit 0 ;;
        --inventory) inventory=1 ;;
        --distance) distance=1 ;;
        --kamotsu|--harness|--output|--program|--reuse-imports|--checked|--report|--lean-mb)
            (($#)) && [[ $1 && $1 != --* ]] || bad
            case $flag in
                --kamotsu) compiler=$1 ;;
                --harness) harness=$1 ;;
                --output) output=$1 ;;
                --program) program=$1 ;;
                --reuse-imports) imports=$1 ;;
                --checked) checked=$1 ;;
                --report) report=$1 ;;
                --lean-mb) memory=$1 ;;
            esac
            shift ;;
        *) bad ;;
    esac
done
mode=long table=minimum prior=-
if ((inventory)); then
    [[ ! $program && ! $harness && ! $imports && ! $output && ! $memory ]] || bad
    mode=inventory
    if [[ $checked ]]; then
        prior=$(cd "$checked" && pwd -P)
        mode=checked
    fi
    if ((distance)); then
        [[ $checked ]] || { echo 'expected the checked Distance release' >&2; exit 1; }
        mode=distance
    fi
else
    [[ $compiler && $harness && ! $checked && ! $report ]] || bad
    if [[ $program ]]; then
        ((distance == 0)) || bad
        case $program in distance|loop|rec) table=$program ;; *) bad ;; esac
        mode=short
        memory=${memory:-6500}
        [[ $memory =~ ^[1-9][0-9]*$ ]] || bad
    else
        [[ ! $memory ]] || bad
        if ((distance)); then table=distance; fi
    fi
    if [[ $imports ]]; then prior=$(cd "$imports" && pwd -P); fi
fi
version=$(<"$s1/../../lean-toolchain")
version=${version##*:v}
[[ $(lean --version) == "Lean (version $version,"* ]] || {
    echo "expected Lean $version" >&2
    exit 1
}
work=$(mktemp -d "${TMPDIR:-/tmp}/s1-direct.XXXXXXXX")
work=$(cd "$work" && pwd -P)
cleanup() {
    # The local copy inherits the read-only installer directory. Keep it
    # frozen until all the checks have finished.
    local stages="$work/frozen/libexec/makoto"
    if [[ -d $stages && ! -L $stages ]]; then chmod u+w "$stages"; fi
    rm -rf "$work"
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM
tree=${output:-$work/tree}
mkdir -- "$tree"
tree=$(cd "$tree" && pwd -P)
if [[ $compiler ]]; then
    [[ -f $compiler ]] || exit 1
    export KAMOTSU=${KAMOTSU:-$compiler}
fi
build() { sh "$s1/service_build.sh" "$1" "$work/build-$1"; }
S1_SCALAR=${S1_SCALAR:-$(build s1_scalar)}
S1_PACKAGE=${S1_PACKAGE:-$(build s1_package)}
if [[ ! ${S1_RENDER_DRIVER:-} ]]; then
    mkdir "$work/render"
    sh "$render/build.sh" "$work/render"
    S1_RENDER_DRIVER=$work/render/target/debug/s1_render
fi
export S1_SCALAR S1_RENDER_DRIVER
: >"$work/empty-file"
if ((inventory)); then
    if [[ $prior != - ]]; then
        for file in "$prior"/CoreVCNative{Kernel,Observed,Inputs[0-9]*,Goal[0-9]*,Example}.lean; do
            if [[ -f $file ]]; then cp "$file" "$tree/"; fi
        done
    fi
    if ((distance)); then
        cmp "$prior/main.mkt" "$s1/core_vc_calls/main.mkt" || {
            echo 'expected the checked Distance release' >&2
            exit 1
        }
        driver=${S1_PRODUCTION_DRIVER:-$(build s1_production)}
        "$driver" templates "$render/templates/direct" 0 >"$work/templates"
        "$S1_SCALAR" direct-distance "$work/templates" >"$work/request"
        "$S1_RENDER_DRIVER" --direct "$work/request" "$s1/CoreVCCallExample.lean" \
            >"$tree/CoreVCNativeDistance.lean"
    fi
else
    # shellcheck source=production/operations.sh
    source "$s1/production/operations.sh"
    production_init
    : "${default_definitions:?}"
    export S1_PRODUCTION_DRIVER=$driver
    RECEIPT_IDENTITY=${RECEIPT_IDENTITY:-$(build receipt_identity)}
    SCALAR_SOURCES=${SCALAR_SOURCES:-$(build scalar_sources)}
    KERNEL_CASES=${KERNEL_CASES:-$(build kernel_cases)}
    KERNEL_MODEL=${KERNEL_MODEL:-$(build kernel_model)}
    export RECEIPT_IDENTITY SCALAR_SOURCES KERNEL_CASES KERNEL_MODEL
    KAMOTSU=$compiler
    freeze_compiler
    : "${digest:?}"
    cp "$harness" "$work/test-harness"
    chmod 0555 "$work/test-harness"
    harness_pin=$(KAMOTSU="$work/test-harness" compiler_digest)
    echo "Frozen kamotsu sha256 $digest"
    echo "Frozen test-harness sha256 $harness_pin"
    observer=${S1_PRODUCTION_OBSERVER:-}
    if [[ ! $observer ]]; then
        observer=$work/observe
        compile_observer production "$observer" 0
    fi
    case $table in
        minimum) source=$s1/core_vc_calls/minimum.mkt result=Calls.Checked ;;
        distance) source=$s1/core_vc_calls/main.mkt result=Calls.Checked ;;
        loop) source=$s1/core_vc_loop/main.mkt result=Count.all_inputs ;;
        rec) source=$s1/core_vc_rec/main.mkt result=Climb.all_inputs ;;
    esac
    config=$pkg/templates/$table.json
    count=$("$S1_SCALAR" direct-count "$config")
    observe_case "$tree" "$source" "$work/empty-file" flow "$count" "$default_definitions"
    "$S1_SCALAR" direct-projected "$tree/core.json" "$tree/inventory.json"
    printf '[]' >"$work/open"
    cold_jobs=1 verify_release "$tree" "$default_definitions" "$work/open" pure "$tree" >"$work/verified"
    echo 'Ordinary and locked releases verified and identical.'
    "$S1_SCALAR" trace-plan "$tree" "$config" "$table" >"$work/trace-plan"
    while read -r i id key; do
        (PATH=/usr/bin:/bin ELAN_HOME="$work/absent" PROOF_OBSERVE="$work/test-harness" \
            MAKOTOC="$(dirname "$KAMOTSU")/makotoc" sh "$root/toolchain/nativeproof/observe/observe.sh" replay --output "$tree/trace$i.json" \
            --package "$tree/locked" --goal "$id" --archive "$tree/locked/target/release/arith.ofuda" \
            --evidence "$tree/locked/target/release/arith.evidence/$key" </dev/null)
    done <"$work/trace-plan"
    mkdir "$work/rendering"
    sh "$pkg/direct.sh" "$table" "$mode" "$tree" "$work/rendering" "$work/trace-plan"
    [[ $(compiler_digest) == "$digest" &&
        $(KAMOTSU="$work/test-harness" compiler_digest) == "$harness_pin" ]] || {
        echo 'compiler or observer changed' >&2
        exit 1
    }
fi

# Check every selected import in its private search path, using only
# complete matching cache pairs explicitly authorized above.
"$S1_SCALAR" direct-roots "$mode" >"$work/roots"
"$S1_PACKAGE" collect "$work/roots" "$s1" "$tree" >"$work/order"
expected=$render/fixtures/direct.json
"$S1_SCALAR" direct-plan "$mode" "$prior" "$tree" "$work" "$expected" >"$work/jobs"
(
    cd "$tree"
    export LEAN_PATH=$tree LEAN_NUM_THREADS=1
    flags=(-j1 -s 131072 -DwarningAsError=true)
    if [[ $memory ]]; then flags+=("-M$memory"); fi
    while read -r name file object; do
        echo "Checking $name"
        if ((inventory)); then
            log=$work/$name.log
            { lean "${flags[@]}" -o "$object" "$file" </dev/null &&
                leanchecker "$name" </dev/null; } >"$log" 2>&1 || {
                tail -c 2400 "$log" >&2
                exit 1
            }
        else
            lean "${flags[@]}" -o "$object" "$file" </dev/null
            leanchecker "$name" </dev/null
            if [[ $mode == short && $name == CoreVCNativeShortControls ]]; then
                lean "${flags[@]}" --stdin <"$render/templates/direct/Audit.lean.in"
            fi
        fi
    done <"$work/jobs"
)
"$S1_SCALAR" direct-report "$mode" "$work" "$expected" >"$work/summary"
if ((inventory)); then
    "$S1_RENDER_DRIVER" --direct "$work/inventory-request" "$work/empty-file" >/dev/null
    if [[ $report ]]; then "$S1_SCALAR" direct-publish "$work/report" "$report"; fi
    cat "$work/summary"
else
    cat "$work/summary"
    echo "Derived $result from the Core bytes and $count direct native receipts."
fi
