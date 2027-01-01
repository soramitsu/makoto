#!/usr/bin/env bash
# Compile only newly staged modules. The scheduler releases an import
# after both Lean tools and its dependency reader have completed.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
work=$1 out=$2 tools=$3 schedule=$4 llvm=$5 adapter=$6
declare -a names sources status workers
while IFS= read -r name; do
    [[ $name =~ ^[A-Za-z_][A-Za-z_0-9]*$ ]] || { echo "bad module name: $name" >&2; exit 1; }
    names+=("$name")
    sources+=("$out/$name.lean")
    status+=('\000')
done <"$work/order"
"$schedule" graph "$work/order" "${sources[@]}" >"$work/plan"

compile() {
    local module=$1
    cd "$out"
    export LEAN_PATH=$out PATH=$tools:$PATH
    echo "Checking $module.lean" >&2
    "$tools/lean" --version >"$work/$module.version"
    {
        "$tools/lean" -j1 -s65536 -o "$module.olean" "$module.lean"
        "$tools/leanchecker" "$module"
    } >"$module.log" 2>&1
    case $module in
        RoomEntry) "$llvm" entry-axioms room "$module.log" ;;
        GroupedEntry) "$llvm" entry-axioms grouped "$module.log" ;;
        AdapterCall) "$adapter" call-axioms "$work/grouped/targets" "$module.log" ;;
        *)
            printf '%s' "$module" >"$work/$module.label"
            "$schedule" project "$here/dependencies.json" "$work/$module.label" "$module.log" ;;
    esac >"$work/$module.checked"
}

# Both macOS Bash 3 and later Bash can wait for a specific child. Each
# worker writes its ordinal when it exits, including on failure.
mkfifo "$work/events"
exec 3<>"$work/events"
trap 'wait' EXIT
trap 'exit 1' HUP INT TERM
pending=${#names[@]}
while (( pending > 0 )); do
    printf '%b' "${status[@]}" >"$work/status"
    "$schedule" ready "$work/plan" "$work/status" >"$work/jobs"
    while IFS= read -r id; do
        [[ ${status[id]} == '\000' ]] || { echo "module ${names[id]} is not waiting" >&2; exit 1; }
        status[id]='\001'
        (
            exec 3>&-
            trap 'printf "%s\n" "$id" >"$work/events"' EXIT
            compile "${names[id]}"
        ) </dev/null &
        workers[id]=$!
    done <"$work/jobs"
    IFS= read -r done_id <&3
    [[ ${status[done_id]} == '\001' ]] || { echo "module ${names[done_id]} is not running" >&2; exit 1; }
    wait "${workers[done_id]}"
    status[done_id]='\002'
    pending=$((pending-1))
done
