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
    mkdir "$work/tools"
    cp "$tools/kamotsu" "$tools/makotoc" "$work/tools/"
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

rebuild_image() {
    local image tool arg
    local -a command
    image=${MACHO_IMAGE:-$(build_reader image)}
    mkdir "$work/build"
    cp "$work/archive/"{main.rs,selfcheck.rs,oracles.rs,timing.rs,kernel.c} "$work/build/"
    for tool in clang rustc; do
        "$release" "$tool" "$family" "$work" >"$work/argv"
        command=()
        while IFS= read -r -d '' arg; do command+=("$arg"); done <"$work/argv"
        [[ ${command[0]} == "$tool" ]]
        (cd "$work/build"; "${command[@]}" >&2)
    done
    cmp "$work/build/kernel.o" "$work/archive/kernel.o" >&2
    echo '["*_4main6corpus3ffi12record_batch","_makoto_23niue_fee_reconciliation_14reconciliation_record_batch"]' >"$work/selectors"
    "$image" relink "$work/archive/measure" "$work/build/measure" "$work/selectors" >"$work/comparison"
    "$release" rebuild "$family" "$work" >"$work/rebuild"
}

replay_release() {
    verify_source
    rebuild_image
    release_inputs "$work/archive" "$1" >"$work/rechecked"
    cmp "$work/manifest" "$work/rechecked" >&2
}
