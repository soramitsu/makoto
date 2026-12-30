#!/bin/sh
# Authenticate the operand extension and check every requested theorem
# group. The independent Z3 projection runs only on fresh inputs and probes.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() {
    echo 'usage: branch_operands.sh --controls'
    echo '       branch_operands.sh --bundle DIR --lean-bin DIR --out DIR [--jobs 1..20]'
    echo '         (--extension FILE | --sail FILE --snapshot FILE) [--halt] [--prefixes] [--arbitrary]'
    echo '         [--trusted-objects DIR [--memory-objects DIR] [--branch-objects DIR]]'
}
for arg do
    case $arg in --help|-h) usage; exit 0 ;; esac
done
work=$(mktemp -d)
work=$(CDPATH='' cd -- "$work" && pwd -P)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
build() {
    sh "$here/../selfhost.sh" "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$here/$1" "$work/$1" >&2 || return 1
    echo "$work/$1"
}
reader=${BRANCH_ARCHIVE:-$(build branch_archive)}
if ! "$reader" options "$@" >"$work/options"; then usage >&2; exit 2; fi
get() { jq -r --arg key "$1" '.[$key] // empty' "$work/options"; }
py=${PYTHON:-python3.12}
observe() { "$py" -OBS "$here/branch_helpers.py" --observe-operands "$work" "$reader"; }
source=$work/branch-operands.json
# The prepared driver has no room for std::sail_syntax. Kamotsu builds this one.
symbolic() {
    if [ -z "${BODY_EXECUTION:-}" ]; then
        BODY_EXECUTION=$work/body_execution/target/debug/body_execution
        mkdir "$work/body_execution"
        cp -R "$here/body_execution/src" "$here/body_execution/Kamotsu.toml" "$work/body_execution/"
        "${KAMOTSU:-kamotsu}" --package "$work/body_execution" build >&2
    fi
    sh "$here/body_execution/run.sh" "$BODY_EXECUTION" "$@"
}
project() {
    snapshot=${SAIL_SNAPSHOT:-$(build sail_snapshot)}
    mkdir "$work/model"
    "$snapshot" snapshot "$2" "$work/model"
    gzip -dc "$work/model/armv9.c.gz" >"$work/model/raw"
    "$snapshot" model "$work/model/raw" "$work/model"
    "$terms" pairs "$1" "$work/model/armv9.c" >"$work/pairs"
    "$terms" "$3" "$work/observations" "$work/pairs" >"$work/jobs"
    symbolic states "$work/jobs" >"$work/states"
    "$terms" "$4" "$work/observations" "$work/states"
}

if [ -n "$(get controls)" ]; then
    checks=${OPERAND_CHECKS:-$(build operand_checks)}
    "$checks" expressions >"$work/expressions"
    "$checks" features "$here/operand_checks/fixtures/features.json" >"$work/features"
    if [ -n "${MAKOTO_TEST_CORRESPONDENCE:-}" ]; then
        arm=$MAKOTO_TEST_CORRESPONDENCE/arm64
        "$reader" extension "$here" "$arm/operands/branch-operands.json" >"$source"
        observe
        "$reader" verify "$arm/operands/operand-reports.json" >"$work/logs"
        "$checks" operands "$work/logs" >/dev/null
        "$reader" probes "$source" "$work/logs" >"$work/probes"
        for i in 0 1 2 3 4; do
            jq -jr ".[$i][0]" "$work/probes" >"$work/changed"
            if "$reader" extension "$here" "$work/changed" >/dev/null 2>>"$work/pins"; then
                echo 'accepted changed operand source' >&2
                exit 1
            fi
            jq -jr ".[$i][1]" "$work/probes" >"$work/changed"
            if "$reader" verify "$work/changed" >/dev/null 2>>"$work/pins"; then
                echo 'accepted changed operand report' >&2
                exit 1
            fi
        done
        if [ -n "${MAKOTO_TEST_SAIL_SOURCE:-}" ] && [ -n "${MAKOTO_TEST_SAIL_SNAPSHOT:-}" ]; then
            "$reader" observations "$arm/observations.json" >"$work/observations"
        fi
    fi
    terms=${BRANCH_TERMS:-$(build branch_terms)}
    symbolic expressions "$work/expressions" >"$work/symbols"
    "$terms" mini "$work/features" >"$work/jobs"
    symbolic states "$work/jobs" >"$work/states"
    "$terms" examples "$work/symbols" "$work/jobs" "$work/states" >"$work/examples"
    if [ -f "$work/pins" ]; then
        jq -Rc . "$work/pins" | jq -cs . >"$work/archive"
    else
        echo null >"$work/archive"
    fi
    if [ -f "$work/observations" ]; then
        project "$MAKOTO_TEST_SAIL_SOURCE" "$MAKOTO_TEST_SAIL_SNAPSHOT" live probes >"$work/live"
    else
        echo null >"$work/live"
    fi
    jq -cs . "$work/examples" "$work/archive" "$work/live" >"$work/transcript"
    "$checks" controls "$work/transcript"
    exit 0
fi

out=$(get out)
if [ -e "$out" ] || [ -L "$out" ]; then echo '--out must be a new directory' >&2; exit 2; fi
version=$("$(get lean-bin)/lean" --version)
"$reader" version "$version" >/dev/null
mkdir "$work/data"
if [ -n "$(get sail)" ]; then
    "$reader" observations "$(get bundle)/arm64/observations.json" >"$work/observations"
    terms=${BRANCH_TERMS:-$(build branch_terms)}
    project "$(get sail)" "$(get snapshot)" fresh project >"$work/projection"
    jq -acS '.[0]' "$work/projection" >"$work/generated"
    jq -acS '.[1]' "$work/projection" >"$work/metadata"
    "$reader" source "$here" "$work/generated" >"$source"
    "$reader" metadata "$work/metadata" >"$work/data/inputs.json"
else
    "$reader" extension "$here" "$(get extension)" >"$source"
fi
"$reader" modules "$here" "$work/options" "$source" >"$work/modules"
observe
"$reader" split "$work/data" "$work/options" "$work/modules" "$work/reports" >"$work/conclusions"
checks=${OPERAND_CHECKS:-$(build operand_checks)}
"$checks" operands "$work/data/operand-reports.json" >/dev/null
if [ -n "$(get halt)" ]; then "$checks" halt "$work/data/halt.log" >/dev/null; fi
if [ -n "$(get prefixes)" ]; then "$checks" prefixes "$work/data/prefixes.log" >/dev/null; fi
if [ -n "$(get arbitrary)" ]; then "$checks" general "$work/data/general.json" >/dev/null; fi
mkdir -- "$out"
cp "$source" "$work/data/"* "$out/"
cat "$work/conclusions"
