#!/bin/sh
# The native archive reader owns the profile, pins, mutation plan and
# receipts. Bind the existing symbolic projection and prior Lean observers.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() {
    echo 'usage: memory_calls.sh --controls --archive DIR --memory DIR'
    echo '       memory_calls.sh --archive DIR --out DIR (--sail FILE --snapshot FILE | --extension FILE)'
    echo '                       (--sources-only | --lean-bin DIR [--jobs 1..20 | --objects DIR])'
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
if [ -n "${MEMORY_ARCHIVE:-}" ]; then
    archive=$(CDPATH='' cd -- "$(dirname "$MEMORY_ARCHIVE")" && pwd -P)/${MEMORY_ARCHIVE##*/}
    ln -s "$archive" "$work/readers/memory_archive"
else
    proof_reader memory_archive
    archive=$reader
fi
if ! "$archive" options "$@" >"$work/options"; then usage >&2; exit 2; fi
[ -s "$work/options" ] || proof_die 'no answer from memory_archive'
get() { jq -r --arg key "$1" '.[$key] // empty' "$work/options"; }
# Read the switches here. A failed command in a condition looks like "no".
controls=$(get controls)
sources_only=$(get sources-only)
objects=$(get objects)
sail=$(get sail)

# probe OPERATION ROW repeats one check on an edited input.
probe() {
    jq -ej '.[1]' "$2" >"$work/key"
    case $1 in
        extension) branch_memory "$work/key" "$work/full" "$work/files" ;;
        shadow)
            jq -ac --slurpfile r "$2" '.[$r[0][1]] = $r[0][2]' "$work/full" >"$work/edited"
            branch_memory "$work/calls" "$work/edited" "$work/files" ;;
        missing)
            jq -ac --slurpfile r "$2" 'del(.[$r[0][1]])' "$work/full" >"$work/edited"
            branch_memory "$work/calls" "$work/edited" "$work/files" ;;
        cache)
            jq -ej --slurpfile r "$2" '$r[0][2] // .[$r[0][1]]' "$work/full" >"$work/$(cat "$work/key").lean"
            jq -ac --slurpfile r "$2" '{($r[0][1]): .[$r[0][1]]}' "$work/full" >"$work/edited"
            branch_cached "$work/edited" "$work" ;;
        verify)
            jq -acS '.[1]' "$2" >"$work/edited"
            proof_call "$work/reply" memory_reports verify "$work/edited" ;;
        *) proof_die 'unknown memory probe' ;;
    esac
}

# Repeat the checks on the archived extension and collect each refusal.
controls() {
    folder=$(get memory)
    branch_file "$work/calls" "$folder/memory-calls.json" 1048576 'bad memory extension'
    branch_memory "$work/calls" "$work/full" "$work/extension"
    branch_file "$work/evidence" "$folder/memory-reports.json" 1048576 'bad memory reports'
    proof_call "$work/reply" memory_archive reports "$work/evidence"
    proof_call "$work/verified" memory_reports verify "$work/evidence"
    branch_join "$work/joined" "$work/full" "$work/extension"
    proof_call "$work/plan" memory_reports plan
    proof_call "$work/probes" memory_archive probes "$work/calls" "$work/evidence" "$work/plan"
    jq -acn --slurpfile j "$work/joined" --slurpfile n "$work/verified" '[($j[0] | length), $n[0]]' >"$work/facts"
    jq -c '.[]' "$work/probes" >"$work/rows"
    while IFS= read -r row; do
        printf '%s\n' "$row" >"$work/row"
        operation=$(jq -r '.[0]' "$work/row")
        : >"$work/refusal"
        branch_attempt probe "$operation" "$work/row" >/dev/null 2>"$work/refusal"
        if [ "$outcome" = 0 ]; then : >"$work/refusal"
        elif [ ! -s "$work/refusal" ]; then proof_die "failed memory probe $operation"; fi
        jq -ac --rawfile r "$work/refusal" '. + [$r | sub("^\\s+"; "") | sub("\\s+$"; "")]' "$work/facts" >"$work/next"
        mv "$work/next" "$work/facts"
    done <"$work/rows"
    branch_canonical "$work/facts" "$work/observed"
    proof_call "$work/answer" memory_reports controls "$work/observed"
    cat "$work/answer"
}

# Bind the prior proof readers, the import graph and the Lean workers.
observe() {
    data=$(CDPATH='' cd -- "$out" && pwd -P)
    source=$(get extension)
    branch_file "$work/calls" "${source:-$work/generated}" 1048576 'bad memory extension'
    branch_memory "$work/calls" "$work/full" "$work/extension"
    cp "$work/calls" "$data/memory-calls.json"
    count=$(jq length "$work/full")
    added=$(jq length "$work/extension")
    echo "Authenticated $count prior and $added extension modules."
    [ -z "$sources_only" ] || return 0
    lean=$(get lean-bin)
    lean=$(CDPATH='' cd -- "$lean" && pwd -P)
    version=$("$lean/lean" --version)
    proof_call "$work/reply" memory_archive version "$version"
    printf '%s' "$version" >"$work/version"
    export LEAN_NUM_THREADS=1
    if [ -n "$objects" ]; then
        cache=$(CDPATH='' cd -- "$objects" && pwd -P)
        branch_cached "$work/full" "$cache"
        branch_file "$work/logs" "$bundle/all-reports.json" 2097152 'missing prior reports'
        branch_names "$work/full" "$work/names"
        branch_names "$work/logs" "$work/others"
        proof_call "$work/reply" memory_archive cached "$work/names" "$work/others"
        branch_verify "$work/logs" "$work/base"
        echo "Trusting the existing $count compiled dependencies. Checked source bytes and prior reports."
        branch_cold_memory "$data/lean" "$work/extension" "$cache" "$work/own"
    else
        jobs=$(get jobs)
        branch_join "$work/joined" "$work/full" "$work/extension"
        branch_canonical "$work/joined" "$work/files"
        branch_replay "$work/files" "$data/lean" "${jobs:-1}" "$work/all"
        branch_select "$work/all" "$work/full" "$work/first"
        branch_verify "$work/first" "$work/base"
        branch_select "$work/all" "$work/extension" "$work/own"
        branch_canonical "$work/all" "$data/all-reports.json"
    fi
    branch_canonical "$work/own" "$work/reports"
    proof_call "$work/count" memory_reports verify "$work/reports"
}
bundle=$(get archive)
if [ -n "$controls" ]; then
    branch_dependencies "$bundle" "$work/base" "$work/full"
    controls
    finished=yes
    exit 0
fi
out=$(get out)
mkdir -- "$out"
if [ -n "$sail" ]; then
    sh "$here/memory_sources.sh" --memory-projection "$work"
    branch_answer "$work/generated" "$archive" source "$here" "$work/modules"
    branch_answer "$work/inputs" "$archive" metadata "$work/observations" "$work/terms"
    cp "$work/inputs" "$out/inputs.json"
fi
branch_dependencies "$bundle" "$work/base" "$work/full"
observe
if [ -n "$sources_only" ]; then
    echo 'Skipped kernel replay (--sources-only).'
    finished=yes
    exit 0
fi
branch_answer "$work/reply" "$archive" reports "$work/reports"
version=$(cat "$work/version")
count=$(cat "$work/count")
branch_answer "$work/summary" "$archive" summary "$work/options" "$version" "$count"
cp "$work/reports" "$out/memory-reports.json"
head -n 1 "$work/summary" >"$out/summary.json"
tail -n +2 "$work/summary"
finished=yes
