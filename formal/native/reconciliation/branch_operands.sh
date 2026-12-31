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
[ -s "$work/options" ] || proof_die 'no answer from branch_archive'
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
    if [ -z "${BODY_EXECUTION:-}" ] && [ -n "${PROOF_READERS:-}" ] && [ -x "$PROOF_READERS/body_execution" ]; then
        BODY_EXECUTION=$PROOF_READERS/body_execution
    fi
    if [ -z "${BODY_EXECUTION:-}" ]; then
        BODY_EXECUTION=$work/body_execution/target/debug/body_execution
        mkdir "$work/body_execution"
        cp -R "$here/body_execution/src" "$here/body_execution/Kamotsu.toml" "$work/body_execution/"
        "${KAMOTSU:-kamotsu}" --package "$work/body_execution" build >&2
    fi
    sh "$here/body_execution/run.sh" "$BODY_EXECUTION" "$1" "$2" >"$3"
    [ -s "$3" ] || proof_die 'no answer from body_execution'
}
# project SAIL SNAPSHOT fresh|live project|probes OUTPUT
project() {
    snapshot=${SAIL_SNAPSHOT:-$(build sail_snapshot)}
    mkdir "$work/model"
    "$snapshot" snapshot "$2" "$work/model"
    [ -s "$work/model/armv9.c.gz" ] || proof_die 'no answer from sail_snapshot'
    gzip -dc "$work/model/armv9.c.gz" >"$work/model/raw"
    "$snapshot" model "$work/model/raw" "$work/model"
    [ -s "$work/model/armv9.c" ] || proof_die 'no answer from sail_snapshot'
    branch_answer "$work/pairs" "$terms" pairs "$1" "$work/model/armv9.c"
    branch_answer "$work/jobs" "$terms" "$3" "$work/observations" "$work/pairs"
    symbolic states "$work/jobs" "$work/states"
    branch_answer "$5" "$terms" "$4" "$work/observations" "$work/states"
}

if [ -n "$controls" ]; then
    checks=${OPERAND_CHECKS:-$(build operand_checks)}
    branch_answer "$work/expressions" "$checks" expressions
    branch_answer "$work/features" "$checks" features "$here/operand_checks/fixtures/features.json"
    if [ -n "${MAKOTO_TEST_CORRESPONDENCE:-}" ]; then
        arm=$MAKOTO_TEST_CORRESPONDENCE/arm64
        branch_answer "$source" "$archive" extension "$here" "$arm/operands/branch-operands.json"
        observe
        branch_answer "$work/logs" "$archive" verify "$arm/operands/operand-reports.json"
        branch_answer "$work/reply" "$checks" operands "$work/logs"
        branch_answer "$work/probes" "$archive" probes "$source" "$work/logs"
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
            branch_answer "$work/observations" "$archive" observations "$arm/observations.json"
        fi
    fi
    terms=${BRANCH_TERMS:-$(build branch_terms)}
    symbolic expressions "$work/expressions" "$work/symbols"
    branch_answer "$work/jobs" "$terms" mini "$work/features"
    symbolic states "$work/jobs" "$work/states"
    branch_answer "$work/examples" "$terms" examples "$work/symbols" "$work/jobs" "$work/states"
    if [ -f "$work/pins" ]; then
        jq -Rc . "$work/pins" | jq -cs . >"$work/archive"
    else
        echo null >"$work/archive"
    fi
    if [ -f "$work/observations" ]; then
        project "$MAKOTO_TEST_SAIL_SOURCE" "$MAKOTO_TEST_SAIL_SNAPSHOT" live probes "$work/live"
    else
        echo null >"$work/live"
    fi
    jq -cs . "$work/examples" "$work/archive" "$work/live" >"$work/transcript"
    branch_answer "$work/reply" "$checks" controls "$work/transcript"
    cat "$work/reply"
    finished=yes
    exit 0
fi

out=$(get out)
if [ -e "$out" ] || [ -L "$out" ]; then echo '--out must be a new directory' >&2; exit 2; fi
tools=$(get lean-bin)
version=$("$tools/lean" --version)
branch_answer "$work/reply" "$archive" version "$version"
if [ -n "$sail" ]; then
    folder=$(get bundle)
    branch_answer "$work/observations" "$archive" observations "$folder/arm64/observations.json"
    terms=${BRANCH_TERMS:-$(build branch_terms)}
    model=$(get snapshot)
    project "$sail" "$model" fresh project "$work/projection"
    jq -acS '.[0]' "$work/projection" >"$work/generated"
    jq -acS '.[1]' "$work/projection" >"$work/metadata"
    branch_answer "$source" "$archive" source "$here" "$work/generated"
    branch_answer "$work/data/inputs.json" "$archive" metadata "$work/metadata"
else
    calls=$(get extension)
    branch_answer "$source" "$archive" extension "$here" "$calls"
fi
branch_answer "$work/modules" "$archive" modules "$here" "$work/options" "$source"
observe
branch_answer "$work/conclusions" "$archive" split "$work/data" "$work/options" "$work/modules" "$work/reports"
checks=${OPERAND_CHECKS:-$(build operand_checks)}
branch_answer "$work/reply" "$checks" operands "$work/data/operand-reports.json"
if [ -n "$halt" ]; then branch_answer "$work/reply" "$checks" halt "$work/data/halt.log"; fi
if [ -n "$prefixes" ]; then branch_answer "$work/reply" "$checks" prefixes "$work/data/prefixes.log"; fi
if [ -n "$arbitrary" ]; then branch_answer "$work/reply" "$checks" general "$work/data/general.json"; fi
mkdir -- "$out"
cp "$source" "$work/data/"* "$out/"
cat "$work/conclusions"
finished=yes
