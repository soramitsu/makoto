#!/bin/sh
# Observe two pinned recorder profiles or replay both with fresh Lean code.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() {
    echo 'usage: integrated_runner.sh --packet DIR [--observations] [--records DIR]'
    echo '       [--request FILE --lean-bin DIR] (--archive DIR | --out DIR)'
    echo '       integrated_runner.sh --retail [--policy] --evidence DIR'
    echo '       (--archive DIR | --out DIR --build DIR --gmp DIR)'
}
die() { echo "$*" >&2; exit 1; }
case ${1:-} in --help|-h) usage; exit 0 ;; esac
work=$(mktemp -d)
work=$(CDPATH='' cd -- "$work" && pwd -P)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
build() {
    mkdir "$work/$1"
    cp -R "$here/$1/src" "$here/$1/Kamotsu.toml" "$work/$1/"
    "${KAMOTSU:-kamotsu}" --package "$work/$1" build >&2
    echo "$work/$1/target/debug/$1"
}
reader=${RETAIL_VIEWS:-$(build retail_views)}
profiles=$here/retail_views/profiles.json
if ! "$reader" options "$@" >"$work/options"; then usage >&2; exit 2; fi
get() { jq -r --arg key "$1" '.[$key] // empty' "$work/options"; }
out=$(get out)
dest=${out:-$(get archive)}

# Archive mode reads data only. A fresh recorder uses the pinned model,
# runtime and object and the current sources for all observation sites.
record() {
    build_dir=$(get build)
    gmp=$(get gmp)
    [ -n "$build_dir" ] && [ -n "$gmp" ] || die 'need --build and --gmp'
    gmp=$(CDPATH='' cd -- "$gmp" && pwd -P)
    snapshot=${SAIL_SNAPSHOT:-$(build sail_snapshot)}
    mkdir "$work/input"
    "$reader" stage "$profile" "$profiles" "$build_dir" "$work" >/dev/null
    "$snapshot" instrument "$work/rts.c" >"$work/input/rts.c"
    "$snapshot" adapter "$work/model" "$work/input"
    "$snapshot" continuous "$here" "$work/input"
    (
        cd "$work/input"
        clang -I "$gmp/include" -DHAVE_SETCONFIG -DMAKOTO_SAIL_TRACE -DMAKOTO_SAIL_CONTINUOUS \
            -O2 -o "$work/input/sail-steps" vector_sail.c armv9.o elf.c rts.c sail.c sail_failure.c \
            sail_config.c cJSON.c -L "$gmp/lib" -lgmp -lz
    )
    "$reader" manifest "$profile" "$profiles" "$work/input" >"$work/manifest"
    "$reader" check-build "$profile" "$work/manifest" >"$work/build"
    mkdir -m 700 -- "$out"
    cp "$work/build" "$out/build.json"
}
if [ -n "$(get retail)" ]; then
    echo 'Rechecking source ledger, boot image and reference'
    profile=integrated
    if [ -n "$(get policy)" ]; then profile=constraint-policy; fi
    "$reader" profiles "$profiles" >"$work/profiles"
    mode=saved
    if [ -n "$out" ]; then
        record
        mode=measured
    else
        "$reader" check-build "$profile" "$dest/build.json" >"$work/build"
    fi
    "${PYTHON:-python3.12}" -B "$here/regenerated_run.py" --observe-continuous "$(get evidence)" \
        "$dest" "$work" "$mode"
    "$reader" observed "$profile" "$work/profiles" "$work/build" "$work/versions" "$work/stats" >"$work/report"
    "$reader" "$mode" "$dest" "$work/report"
    exit 0
fi

"$reader" issued "$(get packet)" "$profiles" >"$work/bundle"
observations=$(get observations)
records=$(get records)
if [ -n "$observations" ]; then
    identity=$("$reader" identity "$work/bundle")
    echo "Continuous reference $identity"
else
    "$reader" sources "$here" >"$work/sources"
fi
if [ -n "$records" ]; then
    for profile in integrated constraint-policy; do
        label=retail
        if [ "$profile" = constraint-policy ]; then label=policy-retail; fi
        count=$("$reader" recording "$profile" "$work/bundle" "$records/$label")
        echo "Checked $count recorded streams for $profile"
    done
fi
if [ -n "$observations" ]; then
    if [ -n "$out" ]; then
        [ -n "$records" ] || die 'fresh comparison needs both sets of --records'
        mkdir -m 700 -- "$out"
        "$reader" publish "$work/bundle" "$out" >/dev/null
    else
        "$reader" archive "$work/bundle" "$dest" >/dev/null
    fi
    exit 0
fi

run_lean() {
    tools=$(CDPATH='' cd -- "$lean" && pwd -P)
    planner=${KERNEL_BUNDLE:-$(build kernel_bundle)}
    links=${DISPATCH_LINKS:-$(build dispatch_links)}
    mkdir "$work/lean"
    "$planner" dispatch "$work/sources" "$work/lean" >"$work/plan"
    (
        cd "$work/lean"
        export LEAN_PATH="$PWD" LEAN_NUM_THREADS=1 PATH="$tools:$PATH"
        version=$("$tools/lean" --version)
        case "$version" in 'Lean (version 4.30.0,'*) ;; *) die 'requires Lean 4.30.0' ;; esac
        observe() {
            log=$1
            shift
            if ! "$@" < /dev/null >"$log" 2>&1 || grep -Eq 'sorryAx|ofReduceBool' "$log"; then
                tail -c 3000 "$log" >&2
                exit 1
            fi
        }
        count=0
        while read -r wave name; do
            test -n "$wave" || exit 1
            observe "$name.log" "$tools/lean" -j1 -s131072 -DwarningAsError=true -o "$name.olean" "$name.lean"
            observe "$name.checked" "$tools/leanchecker" "$name"
            count=$((count+1))
            echo "$count/5 $name"
        done <"$work/plan"
        test "$count" -eq 5
    )
    "$reader" logs "$work/lean" "$work/sources" "$work" >"$work/logs"
    proved=$("$links" verified "$work/prints" "$work/logs")
    test "$proved" = 7 || die 'unexpected Lean dependency list'
    STEP_PROJECT=${STEP_PROJECT:-$(build step_project)}
    STEP_CONTROLS=${STEP_CONTROLS:-$(build step_controls)}
    export STEP_PROJECT STEP_CONTROLS
    sh "$here/step_project/runner.sh" compile "$tools" "$work/lean" "$work/sources"
}

lean=$(get lean-bin)
request=$(get request)
if [ -n "$out" ]; then
    [ -n "$lean" ] && [ -n "$request" ] && [ -n "$records" ] || die 'need --request, --lean-bin and --records'
    "$reader" request "$work/bundle" "$request" "$work" >"$work/request"
    run_lean
    for label in retail policy-retail; do
        dir=$work/$label
        mkdir "$dir"
        cp "$work/request" "$dir/boot"
        cp "$work/expected" "$dir/expected"
        sh "$here/step_project/runner.sh" execute "$work/lean/check-steps" "$records/$label/run" "$dir"
        "$reader" history "$records/$label/run" >"$work/reference"
        cmp "$work/reference" "$dir/schedule"
        steps=$(jq -er .steps "$dir/execution")
        controls=$(jq -er length "$dir/controls")
        echo "$label $steps steps, $controls damaged streams rejected"
    done
    "$reader" fresh "$work" "$dest"
else
    [ -z "$lean$request" ] || die 'archive mode does not run the native interpreter'
    "$reader" request "$work/bundle" "$dest/request" "$work" >"$work/request"
    if [ -n "$records" ]; then
        for label in retail policy-retail; do
            "$reader" history "$records/$label/run" >/dev/null
        done
    fi
    "$reader" compare "$work" "$dest"
fi
