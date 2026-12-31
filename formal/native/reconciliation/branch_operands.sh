#!/bin/sh
# Authenticate the operand extension and check every requested theorem
# group. The independent Z3 projection runs only on fresh inputs and probes.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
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
. "$here/proof_host.sh"
. "$here/branch_host.sh"
proof_start
# macOS sh can end early with status 0. Only a finished run may succeed.
finished=
trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
build() {
    if [ -n "${PROOF_READERS:-}" ] && [ -x "$PROOF_READERS/$1" ]; then echo "$PROOF_READERS/$1"; return; fi
    sh "$here/../selfhost.sh" "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$here/$1" "$work/$1" >&2 || return 1
    echo "$work/$1"
}
archive=${BRANCH_ARCHIVE:-$(build branch_archive)}
archive=$(CDPATH='' cd -- "$(dirname "$archive")" && pwd -P)/${archive##*/}
if ! "$archive" options "$@" >"$work/options"; then usage >&2; exit 2; fi
get() { jq -r --arg key "$1" '.[$key] // empty' "$work/options"; }
# Read the switches here. A failed command in a condition looks like "no".
controls=$(get controls)
sail=$(get sail)
halt=$(get halt)
prefixes=$(get prefixes)
arbitrary=$(get arbitrary)
ln -s "$archive" "$work/readers/branch_archive"
# Bind the verified prior modules and a warm or cold Lean worker.
observe() {
    folder=$(get bundle)
    [ -z "$controls" ] || folder=$MAKOTO_TEST_CORRESPONDENCE
    branch_prior "$folder"
    branch_join "$work/deps" "$work/prior/full" "$work/prior/memory" "$work/prior/branch"
    branch_operands "$work/branch-operands.json" "$work/deps" "$work/extension"
    [ -z "$controls" ] || return 0
    branch_canonical "$work/options" "$work/notice"
    proof_call "$work/reply" branch_archive notice "$work/notice"
    cat "$work/reply"
    lean=$(get lean-bin)
    lean=$(CDPATH='' cd -- "$lean" && pwd -P)
    cache=$(get trusted-objects)
    if [ -n "$cache" ]; then
        mkdir "$work/warm"
        other=$(get memory-objects)
        branch_link "$work/warm" "$work/prior/full" "$cache"
        branch_link "$work/warm" "$work/prior/memory" "${other:-$cache}"
        other=$(get branch-objects)
        branch_link "$work/warm" "$work/prior/branch" "${other:-$cache}"
        branch_canonical "$work/modules" "$work/files"
        echo '[]' >"$work/order"
        branch_warm "$work/warm" "$work/files" "$work/order" "$work/logs"
    else
        branch_join "$work/entire" "$work/deps" "$work/modules"
        branch_canonical "$work/entire" "$work/files"
        jobs=$(get jobs)
        branch_replay "$work/files" "$work/cold" "${jobs:-1}" "$work/all"
        branch_ledger "$work/all" 'changed branch reports'
        branch_select "$work/all" "$work/modules" "$work/logs"
    fi
    branch_canonical "$work/logs" "$work/reports"
}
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

if [ -n "$controls" ]; then
    checks=${OPERAND_CHECKS:-$(build operand_checks)}
    "$checks" expressions >"$work/expressions"
    "$checks" features "$here/operand_checks/fixtures/features.json" >"$work/features"
    if [ -n "${MAKOTO_TEST_CORRESPONDENCE:-}" ]; then
        arm=$MAKOTO_TEST_CORRESPONDENCE/arm64
        "$archive" extension "$here" "$arm/operands/branch-operands.json" >"$source"
        observe
        "$archive" verify "$arm/operands/operand-reports.json" >"$work/logs"
        "$checks" operands "$work/logs" >/dev/null
        "$archive" probes "$source" "$work/logs" >"$work/probes"
        for i in 0 1 2 3 4; do
            jq -jr ".[$i][0]" "$work/probes" >"$work/changed"
            if "$archive" extension "$here" "$work/changed" >/dev/null 2>>"$work/pins"; then
                echo 'accepted changed operand source' >&2
                exit 1
            fi
            jq -jr ".[$i][1]" "$work/probes" >"$work/changed"
            if "$archive" verify "$work/changed" >/dev/null 2>>"$work/pins"; then
                echo 'accepted changed operand report' >&2
                exit 1
            fi
        done
        if [ -n "${MAKOTO_TEST_SAIL_SOURCE:-}" ] && [ -n "${MAKOTO_TEST_SAIL_SNAPSHOT:-}" ]; then
            "$archive" observations "$arm/observations.json" >"$work/observations"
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
    finished=yes
    exit 0
fi

out=$(get out)
if [ -e "$out" ] || [ -L "$out" ]; then echo '--out must be a new directory' >&2; exit 2; fi
tools=$(get lean-bin)
version=$("$tools/lean" --version)
"$archive" version "$version" >/dev/null
if [ -n "$sail" ]; then
    folder=$(get bundle)
    "$archive" observations "$folder/arm64/observations.json" >"$work/observations"
    terms=${BRANCH_TERMS:-$(build branch_terms)}
    model=$(get snapshot)
    project "$sail" "$model" fresh project >"$work/projection"
    jq -acS '.[0]' "$work/projection" >"$work/generated"
    jq -acS '.[1]' "$work/projection" >"$work/metadata"
    "$archive" source "$here" "$work/generated" >"$source"
    "$archive" metadata "$work/metadata" >"$work/data/inputs.json"
else
    calls=$(get extension)
    "$archive" extension "$here" "$calls" >"$source"
fi
"$archive" modules "$here" "$work/options" "$source" >"$work/modules"
observe
"$archive" split "$work/data" "$work/options" "$work/modules" "$work/reports" >"$work/conclusions"
checks=${OPERAND_CHECKS:-$(build operand_checks)}
"$checks" operands "$work/data/operand-reports.json" >/dev/null
if [ -n "$halt" ]; then "$checks" halt "$work/data/halt.log" >/dev/null; fi
if [ -n "$prefixes" ]; then "$checks" prefixes "$work/data/prefixes.log" >/dev/null; fi
if [ -n "$arbitrary" ]; then "$checks" general "$work/data/general.json" >/dev/null; fi
mkdir -- "$out"
cp "$source" "$work/data/"* "$out/"
cat "$work/conclusions"
finished=yes
