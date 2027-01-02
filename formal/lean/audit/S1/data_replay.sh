#!/usr/bin/env bash
# Archive bindings and process helpers shared by the data proofs.
# The driver supplies here, root, work, job, tree, jobs and reuse.
data_init() {
    native=$root/formal/native
    pkg=$native/s1_package
    templates=$native/s1_data/templates
    historical=d049ba5efbd9b0e7f837b645bf3caf30cdea07438f23aa91cbcb56937ea90657
    build() { sh "$here/service_build.sh" "$1" "$job/build-$1"; }
    S1_DATA=${S1_DATA:-$(build s1_data)}
    S1_PACKAGE=${S1_PACKAGE:-$(build s1_package)}
    S1_CALLS=${S1_CALLS:-$(build s1_calls)}
    KERNEL_MODEL=${KERNEL_MODEL:-$(build kernel_model)}
    kernel_source=$root/toolchain/nativeproof/np_audited.mkt
    if [[ ${historical_kernel:-0} == 1 ]]; then
        # Read the fixed host as data. Neither the revision nor its
        # whole-file digest can be selected by the supplied archive.
        kernel_source=$job/historical-pin.mkt
        git -C "$root" --no-replace-objects cat-file blob \
            "$historical:crates/kamotsu/src/native_proof/kernel.rs" |
            "$KERNEL_MODEL" archive-pin 940db309c8441733487d083352e0ab19d035977698c8a0188cb98d4805b80135 \
                >"$kernel_source" || return 1
        echo "Checking the profile-3 kernel at $historical" >&2
    fi
    KERNEL_CASES=${KERNEL_CASES:-$(build kernel_cases)}
    SCALAR_SOURCES=${SCALAR_SOURCES:-$(build scalar_sources)}
    RECEIPT_IDENTITY=${RECEIPT_IDENTITY:-$(build receipt_identity)}
}

# Reconstruct each statement independently before reading the derived
# goal and base identities. Compare all direct calls with kernel_cases.
observe_archive() {
    local archive=$1 name=$2 dir=$3 mode=prove n calls i
    if [[ -f "$archive/$name/ofuda.json" ]]; then mode=ofuda; fi
    "$S1_DATA" "$mode" "$archive" "$name" "$dir" >"$dir/counts"
    read -r n calls <"$dir/counts"
    for ((i=0; i<n; i++)); do
        "$SCALAR_SOURCES" --mixed "$dir/$i.goal.json" >/dev/null
    done
    for ((i=0; i<calls; i++)); do
        "$KERNEL_CASES" matrix "$dir/$i.matrix" >"$dir/$i.observed"
        "$S1_DATA" observation "$dir/$i.expected" "$dir/$i.observed"
    done
    "$RECEIPT_IDENTITY" domain "$dir/manifest" "$root/formal/lean/Makoto/Prelude.lean" \
        "$dir/statements" >"$dir/domain"
    "$S1_DATA" check "$dir" >"$dir/base"
}

checked_kernel() {
    local dir=$1
    : >"$dir/empty"
    "$KERNEL_MODEL" pinned "$dir/frame" "$kernel_source" \
        "$dir/empty" "$dir"
    "$S1_DATA" matched "$dir" "$templates" >"$dir/checker"
}

# The historical Core has different guard instructions. Its erased
# functions must be compared with the program proved at that revision.
# The collector reads only transitive imports, then hashes those sources
# and invalidates reused objects whenever an import changes.
stage_checker_sources() {
    if [[ ${historical_kernel:-0} == 1 ]]; then
        git -C "$root" --no-replace-objects archive "$historical" -- \
            'formal/lean/audit/NativeProof/*.lean' |
            tar -xf - --strip-components 2 -C "$1"
    fi
}

# Each --reuse root must independently contain the complete, unchanged
# transitive imports of every object selected from that root.
replay_sources() {
    local i base name file obj blocked
    local stage=$job/staged
    stage_checker_sources "$stage"
    "$S1_PACKAGE" collect "$job/roots" "$here" "$stage" >"$job/list"
    "$S1_DATA" modules "$stage" "$job/list" >"$job/all"
    cp "$job/list" "$job/remaining"
    for i in "${!reuse[@]}"; do
        base=$(cd "${reuse[$i]}" && pwd -P)
        while read -r name file; do
            obj=${file%.lean}.olean
            if [[ ! -f $base/$obj || ! -f $base/$file ]] || ! cmp -s "$base/$file" "$stage/$file"; then
                echo "$name"
            fi
        done <"$job/list" >"$job/changed"
        "$S1_PACKAGE" affected "$job/all" "$job/changed" >"$job/impacted"
        cat "$job/fresh" >>"$job/impacted"
        blocked=" $(tr '\n' ' ' <"$job/impacted") "
        while read -r name file; do
            if [[ $blocked == *" $name "* ]]; then
                echo "$name $file"
            else
                obj=${file%.lean}.olean
                mkdir -p "$(dirname "$tree/$file")"
                cp "$stage/$file" "$tree/$file"
                ln -s "$base/$obj" "$tree/$obj"
            fi
        done <"$job/remaining" >"$job/next"
        mv "$job/next" "$job/remaining"
    done
    "$S1_DATA" modules "$stage" "$job/remaining" >"$job/rebuild"
    mkdir "$job/logs"
    "$S1_PACKAGE" incremental "$job/rebuild" "$tree" >"$job/logs/layers"
    sh "$pkg/replay.sh" "$tree" "$job/logs" "$jobs" --modules-only
    "$S1_PACKAGE" transcript "$job/rebuild" "$tree" "$job/logs" >"$job/replay"
    "$S1_DATA" modules "$tree" "$job/list" >"$job/after"
    cmp "$job/all" "$job/after"
}

run_lean() (
    cd "$tree"
    export LEAN_PATH=$tree LEAN_NUM_THREADS=1
    if [[ $1 == --run ]]; then ulimit -s "$(ulimit -H -s)"; fi
    lean -j1 -s131072 -M6800 -DwarningAsError=true "$@" 2>&1
)
