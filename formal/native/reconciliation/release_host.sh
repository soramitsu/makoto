#!/usr/bin/env bash
# The release verifier is supplied locally. Never invoke a program or
# command line from an archive, even after the inventory check succeeds.
# shellcheck source=count_sources.sh
source "$(dirname "$0")/count_sources.sh"

release_init() {
    count_init
    release=${BATCH_RELEASE:-$(build_reader batch_release)}
    baseline=${BASELINE_CHECKS:-$(build_reader baseline_checks)}
    benchmark mixes --recipe >"$work/recipe"
}

release_inputs() {
    "$baseline" inputs "$1" "$tools" "$2" "$work/recipe"
}

time_release() {
    local replay
    replay=${TIMING_REPLAY:-$(build_reader replay)}
    "$replay" "$1/manifest.json" "$1/trials.csv" "$1/measurement.log" --shortest
}

freeze_tools() {
    copy_tools "$tools" "$work/tools"
    tools=$work/tools
}

verify_source() (
    local run=$work/archive folder=$work/archive/package built=$work/locked
    local kernel=$folder/target/release/niue_fee_reconciliation
    mkdir "$built"
    private_copy "$folder/src" "$built/src"
    cp "$folder/Kamotsu.toml" "$folder/Kamotsu.lock" "$built/"
    cd "$work"
    export PATH=/usr/bin:/bin ELAN_HOME=$work/no-lean KAMOTSU_EVIDENCE_CACHE=$work/cache KAMOTSU_JOBS=4
    "$tools/kamotsu" --package "$folder" verify --unreviewed "$kernel.ofuda" "$kernel" >&2
    "$tools/makotoc" emit-c --library --release "$folder" >"$work/kernel.c"
    cmp "$work/kernel.c" "$run/kernel.c" >&2
    "$tools/kamotsu" --package "$built" build --release --unreviewed --locked >&2
    "$release" source "$family" "$work" >"$work/source"
)

# The archived caller is a Rust program and nothing here can link it again.
# Rebuild the C object that went into it. Then read the archived image as
# data and tie it to the recorded digests of the image and its sources.
check_image() {
    local image arg
    local -a command=()
    image=${MACHO_IMAGE:-$(build_reader image)}
    mkdir "$work/build"
    cp "$work/archive/kernel.c" "$work/build/"
    "$release" clang "$family" "$work" >"$work/argv"
    while IFS= read -r -d '' arg; do command+=("$arg"); done <"$work/argv"
    [[ ${command[0]} == clang ]] || { echo "expected a clang command, found ${command[0]}" >&2; exit 1; }
    (cd "$work/build"; "${command[@]}" >&2)
    cmp "$work/build/kernel.o" "$work/archive/kernel.o" >&2
    echo '["*_4main6corpus3ffi12record_batch","_makoto_23niue_fee_reconciliation_14reconciliation_record_batch"]' >"$work/selectors"
    "$image" relink "$work/archive/measure" "$work/archive/measure" "$work/selectors" >"$work/comparison"
    "$release" image "$family" "$work" >"$work/image"
}

# Record the exact files of a threaded caller that the benchmark accepted.
caller_record() {
    local name sum comma=''
    printf '{"thread_cpu":true,"files":{'
    for name in main.rs oracles.rs selfcheck.rs timing.rs kernel.c kernel.o measure; do
        sum=$(shasum -a 256 <"$1/$name")
        printf '%s"%s":"%s"' "$comma" "$name" "${sum%% *}"
        comma=,
    done
    printf '}}\n'
}

replay_release() {
    verify_source
    check_image
    release_inputs "$work/archive" "$1" >"$work/rechecked"
    cmp "$work/manifest" "$work/rechecked" >&2
}
