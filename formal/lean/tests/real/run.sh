#!/bin/sh
# From formal/lean after lake build, run lake env sh tests/real/run.sh.
set -eu
usage() {
    echo 'Usage: tests/real/run.sh [--golden DIR] [--program NAME]... [--goal N]... [--jobs N] [--no-audit] [--record FILE]'
    exit "$1"
}
tests=$(CDPATH='' cd -- "$(dirname -- "$0")/.." && pwd)
lean_root=$(dirname "$tests")
if [ -z "${LEAN_PATH:-}" ]; then
    cd "$lean_root"
    exec lake env sh "$tests/real/run.sh" "$@"
fi
. "$tests/build.sh"
golden="$lean_root/../../crates/ukehi/tests/golden"
cpus=$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 2)
jobs=$((cpus - 2))
if [ "$jobs" -lt 1 ]; then jobs=1; elif [ "$jobs" -gt 12 ]; then jobs=12; fi
programs=
goals=
record=
audit=1
while [ "$#" -gt 0 ]; do
    case $1 in
        --help|-h) usage 0 ;;
        --no-audit) audit=0; shift; continue ;;
        --golden|--program|--goal|--jobs|--record) [ "$#" -ge 2 ] || usage 2 ;;
        *) usage 2 >&2 ;;
    esac
    case $1 in
        --golden) golden=$2 ;;
        --program) programs="$programs $2" ;;
        --goal) case $2 in ''|*[!0-9]*) usage 2 >&2 ;; esac; goals="$goals $2" ;;
        --jobs) case $2 in ''|*[!0-9]*) usage 2 >&2 ;; esac; jobs=$2; [ "$jobs" -gt 0 ] || usage 2 ;;
        --record) record=$2 ;;
    esac
    shift 2
done
if [ ! -d "$golden" ]; then
    echo "Real-goal harness skipped: no golden directory at $golden"
    exit 0
fi
golden=$(CDPATH='' cd -- "$golden" && pwd)
case $record in ''|/*) ;; *) record=$PWD/$record ;; esac
cd "$lean_root"
mkdir -p .lake/real
work=$(mktemp -d "$lean_root/.lake/real/run.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' INT TERM HUP
export golden tests work audit
export LC_ALL=C
build_driver schedule &
schedule_job=$!
build_producer
wait "$schedule_job"
schedule="$work/schedule/target/debug/lean_schedule"
expected="$tests/real/expected.txt"
: > "$work/names"
for path in "$golden"/*/goals.txt; do
    [ -f "$path" ] || continue
    dir=${path%/*}
    program=${dir##*/}
    case $program in ''|*[!A-Za-z0-9_-]*) echo "Invalid program name $program" >&2; exit 1 ;; esac
    echo "$program" >> "$work/names"
done
if ! "$schedule" 0 "$expected" "$work/names" > "$work/programs"; then
    echo "Bad expected.txt or golden program inventory" >&2
    exit 1
fi
: > "$work/packages"
: > "$work/tasks"
: > "$work/goals"
echo ukehi_auto > "$work/auto"
packages=0
while read -r program rejected; do
    pkg="$work/$program"
    mkdir -p "$pkg/MakotoPkg"
    selected=0
    case " $programs " in '  '|*" $program "*) selected=1 ;; esac
    refute="$tests/real/refute/$program.lean"
    mode=2
    if [ "$selected" -eq 1 ] && [ -z "$goals" ]; then
        mode=0
        if [ -f "$refute" ]; then mode=1; fi
    fi
    table="$golden/$program/goals.txt"
    if ! "$schedule" 1 "$expected" "$program" "$table" "$mode" "$refute" > "$pkg/table"; then
        echo "$program: inconsistent goal list, expectations or refutations" >&2
        exit 1
    fi
    [ "$selected" -eq 1 ] || continue
    packages=$((packages+1))
    echo "$program $rejected" >> "$work/packages"
    if [ "$mode" -eq 1 ]; then
        cp "$refute" "$pkg/Refute.lean"
        echo "$program Refute" >> "$work/tasks"
    fi
    proofs="$tests/real/proofs/$program"
    if [ -d "$proofs" ]; then
        find "$proofs" -name '*.proof' -type f > "$pkg/files"
        while IFS= read -r file; do
            if ! (cd "$pkg" && "$schedule" 2 "$table" "$file"); then
                echo "$file: unknown, stale, malformed or duplicate script" >&2
                exit 1
            fi
        done < "$pkg/files"
    fi
    sort -n "$pkg/table" > "$pkg/goals"
    while read -r n want gid; do
        case " $goals " in '  '|*" $n "*) ;; *) continue ;; esac
        echo "$program $n $want $gid" >> "$work/goals"
        echo "$program Auto_G$n" >> "$work/tasks"
        if [ -f "$pkg/$n.proof" ]; then echo "$program Script_G$n" >> "$work/tasks"; fi
    done < "$pkg/goals"
done < "$work/programs"
if [ -n "$goals" ] && [ "$packages" -ne 1 ]; then
    echo "--goal needs exactly one --program" >&2
    exit 2
fi
if [ -s "$work/packages" ]; then
    xargs -n 2 -P "$jobs" sh "$tests/real/worker.sh" < "$work/packages"
fi
if [ -s "$work/tasks" ]; then
    xargs -n 2 -P "$jobs" sh "$tests/real/worker.sh" < "$work/tasks"
fi

failed=0
current=
total=0
autos=0
scripts=0
opens=0
: > "$work/record"
while read -r program n want gid; do
    pkg="$work/$program"
    if [ "$current" != "$program" ]; then
        current=$program
        echo "== $program"
        if [ -f "$pkg/note" ]; then cat "$pkg/note"; fi
    fi
    total=$((total+1))
    read -r result seconds < "$pkg/Auto_G$n.result"
    echo "$program G$n $result $gid" >> "$work/record"
    verdict="ukehi_auto $result (${seconds}s)"
    script=missing
    if [ -f "$pkg/$n.proof" ]; then
        read -r script elapsed < "$pkg/Script_G$n.result"
        verdict="$verdict, script $script (${elapsed}s)"
    fi
    case $want in
        auto) autos=$((autos+1)) ;;
        script) scripts=$((scripts+1)) ;;
        open) opens=$((opens+1)) ;;
    esac
    mark=' '
    if ! "$schedule" 3 "$want" "$result" "$script"; then
        failed=1
        mark='!'
        echo "$program G$n ($gid): expected $want, got $result with script $script" >&2
        if [ "$want $result" = 'open closed' ]; then echo "Refuted goal closed: unsound!" >&2; fi
        cat "$pkg/Auto_G$n.log" >&2
        if [ -f "$pkg/Script_G$n.log" ]; then cat "$pkg/Script_G$n.log" >&2; fi
    fi
    printf '%s  G%-3s %-6s %s  %s\n' "$mark" "$n" "$want" "$verdict" "$gid"
done < "$work/goals"
if [ -n "$record" ]; then cp "$work/record" "$record"; fi
if [ "$failed" -ne 0 ]; then echo "Real-goal harness FAILED" >&2; exit 1; fi
echo "Real-goal harness passed: $total goals in $packages programs ($autos auto, $scripts script, $opens open)"
