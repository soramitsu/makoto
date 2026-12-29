#!/usr/bin/env bash
# Lean runs in one fresh directory per edit. All dependency, mutation
# and diagnostic checks are performed by proof_series.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
usage() {
    echo 'usage: bash lifetime_controls.sh --rebuilt DIR --lean-bin DIR [--jobs 1..4]'
    echo '       [--stage capture|seed|projection|boundary|refill|push|bridge|lifetime] --archive DIR'
    echo '       --stage acquire --lifetime DIR --observed DIR'
}
bad() { usage >&2; exit 2; }
stage=lifetime
archive='' lifetime='' observed='' rebuilt='' lean_bin='' jobs=''
while (( $# )); do
    case $1 in
        -h|--help) usage; exit ;;
        --*=*) set -- "${1%%=*}" "${1#*=}" "${@:2}" ;;
    esac
    [[ $# -ge 2 && $2 && $2 != --* ]] || bad
    case $1 in
        --stage) stage=$2 ;;
        --archive) archive=$2 ;;
        --lifetime) lifetime=$2 ;;
        --observed) observed=$2 ;;
        --rebuilt) rebuilt=$2 ;;
        --lean-bin) lean_bin=$2 ;;
        --jobs) jobs=$2 ;;
        *) bad ;;
    esac
    shift 2
done
[[ $rebuilt && $lean_bin && ( ! $jobs || $jobs == [1-4] ) ]] || bad
case $stage in
    acquire)
        [[ $lifetime && $observed && ! $archive ]] || bad
        jobs=${jobs:-3}
        archive=$lifetime ;;
    capture|seed|projection|boundary|refill|push|bridge|lifetime)
        [[ $archive && ! $lifetime && ! $observed ]] || bad
        if [[ $stage == lifetime || $stage == bridge ]]; then jobs=${jobs:-2}; fi
        jobs=${jobs:-1} ;;
    *) bad ;;
esac
archive=$(cd "$archive" && pwd -P)
rebuilt=$(cd "$rebuilt" && pwd -P)
lean=$(cd "$lean_bin" && pwd -P)/lean
case $stage in
    capture|seed|lifetime|acquire)
        [[ $rebuilt/ != "$archive/"* ]] || { echo 'Supply a trusted rebuild outside the archive' >&2; exit 1; } ;;
esac
work=$(mktemp -d "${TMPDIR:-/tmp}/lifetime.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
plan=$here/proof_series
tool=${PROOF_SERIES:-}
if [[ ! $tool ]]; then
    cp -R "$plan/Kamotsu.toml" "$plan/src" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    tool=$work/target/debug/proof_series
fi
if [[ $stage == acquire ]]; then
    PROOF_SERIES=$tool bash "$here/acquire_verify.sh" --lifetime "$archive" --observed "$observed" --check "$rebuilt" >/dev/null
else
    "$tool" inventory "$stage" "$archive/proof" >"$work/archived"
    "$tool" inventory "$stage" "$rebuilt" >"$work/current"
    cmp "$work/archived" "$work/current" >&2
fi
if [[ $stage == lifetime || $stage == acquire ]]; then
    "$tool" log-controls lifetime "$plan/modules.json" "$rebuilt/LifetimeStack.log" >/dev/null
fi
"$tool" prepare "$stage" "$plan/modules.json" "$plan/$stage.json" "$here" "$rebuilt" "$work" >"$work/list"
export LEAN_PATH=$rebuilt
exercise() (
    local index=$1 name=$2.lean dir=$work/$1 rc=0 first=0 last=0 request=$work/$1.request
    mkdir "$dir"
    "$tool" mutate "$stage" "$request" "$work/$index.input" >"$dir/edit"
    local flags=(-j1 -s65536 -DautoImplicit=false -DwarningAsError=true)
    if [[ $stage == capture ]]; then
        cp "$dir/edit" "$dir/$name"
        : >"$dir/stderr"
        (cd "$dir" && "$lean" "${flags[@]}" "$name") >"$dir/stdout" 2>&1 || rc=$?
    else
        { read -r first; read -r last; cat >"$dir/$name"; } <"$dir/edit"
        (cd "$dir" && "$lean" --json "${flags[@]}" "$name") >"$dir/stdout" 2>"$dir/stderr" || rc=$?
    fi
    "$tool" observation "$stage" "$dir/stdout" "$dir/stderr" "$first" "$last" "$rc" >"$dir/feedback"
    "$tool" diagnose "$stage" "$request" "$dir/feedback" >"$dir/label"
)

# Preserve control order even when Lean processes finish out of order.
pids=()
wait_workers() {
    local failed=0 pid
    for pid in "${pids[@]}"; do wait "$pid" || failed=1; done
    pids=()
    return "$failed"
}
while read -r index module; do
    exercise "$index" "$module" </dev/null &
    pids+=("$!")
    if (( ${#pids[@]} == jobs )); then wait_workers; fi
done <"$work/list"
if (( ${#pids[@]} )); then wait_workers; fi
while read -r index _; do
    cat "$work/$index/label"
    printf '\n'
done <"$work/list" >"$work/labels"
"$tool" results "$stage" "$plan/$stage.json" "$work/labels"
