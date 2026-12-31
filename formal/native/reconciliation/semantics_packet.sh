#!/bin/sh
# Replay an unpacked evidence packet with the checks of this checkout. The
# parent archives are authenticated before they are unpacked, and nothing
# from a packet is executed.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd -- "$here/../../.." && pwd -P)
manifest=$here/packets/manifest.json
pins=$here/packets/inputs.json
usage() {
    echo 'usage: semantics_packet.sh [--stage STAGE] [--jobs N] [--records DIR] PACKET'
    echo "stages: $(jq -r 'to_entries | map(select(.value.jobs) | .key) | join(" ")' "$manifest")"
}
bad() { usage >&2; printf 'semantics_packet.sh: %s\n' "$*" >&2; exit 2; }
stage=semantics
jobs=1
records=
folder=
while [ "$#" -gt 0 ]; do
    case $1 in
        -h|--help) usage; exit 0 ;;
        --stage=*|--jobs=*|--records=*) option=${1%%=*}; value=${1#*=} ;;
        --stage|--jobs|--records)
            [ "$#" -gt 1 ] || bad "$1 needs a value"
            option=$1; value=$2; shift ;;
        --) shift; [ "$#" = 1 ] && [ -z "$folder" ] || bad 'expected one packet folder'; option=; folder=$1 ;;
        -?*) bad "unknown option $1" ;;
        *) [ -z "$folder" ] && [ -n "$1" ] || bad 'expected one packet folder'; option=; folder=$1 ;;
    esac
    case $option in
        --stage) stage=$value ;;
        --jobs) jobs=$value ;;
        --records) [ -n "$value" ] || bad '--records needs a value'; records=$value ;;
    esac
    shift
done
[ -n "$folder" ] || bad 'expected one packet folder'
limit=$(jq -r --arg s "$stage" '.[$s].jobs // empty' "$manifest")
[ -n "$limit" ] || bad "unknown stage $stage"
case $jobs in ''|0*|*[!0-9]*|?????*) bad "$stage requires 1 to $limit jobs" ;; esac
[ "$jobs" -ge 1 ] && [ "$jobs" -le "$limit" ] || bad "$stage requires 1 to $limit jobs"
[ -z "$records" ] || [ "$stage" = integrated ] || bad '--records requires --stage integrated'
folder=$(CDPATH='' cd -- "$folder" && pwd -P)

work=$(mktemp -d "${TMPDIR:-/tmp}/packet.XXXXXXXX")
work=$(CDPATH='' cd -- "$work" && pwd -P)
# macOS /bin/sh ends with status 0 after an unset variable when an EXIT trap
# is set. Only a run that reached its end counts as success.
finished=
trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
. "$here/packet_host.sh"
archive=$(packet_reader sail_archive)
packet_record "$archive" files "$folder" "$root"
packets=$(packet_reader packets)
rows=$(packet_reader packet_records)

# The checks see only these named folders. The area holds the parents.
area=$work/area
mkdir "$area" "$work/logs"
jq -n --arg arm "$here" --arg s1 "$s1" --arg work "$area" --arg stage "$stage" --arg folder "$folder" \
    --arg records "$records" '{arm:$arm,s1:$s1,work:$work} + {($stage):$folder} +
    (if $records == "" then {} else {records:$records} end)' >"$work/paths"
at() { jq -er --arg name "$1" '.[$name]' "$work/paths"; }
# Read a JSON file of at most 1 MiB as sorted JSON.
sorted() {
    [ -f "$1" ] && [ "$(wc -c <"$1")" -le 1048576 ] || packet_die "bad input ${1##*/}"
    jq -cS . "$1"
}

# The final packets also replay all concrete and closure checks.
case $stage in
    semantics) stages='concrete closure semantics' ;;
    closure) stages='concrete closure' ;;
    *) stages=$stage ;;
esac
packet_record "$packets" parents "$stage" "$manifest" >"$work/parents"
jq -r '.[] | .[0] + " " + .[1]' "$work/parents" >"$work/chain"
current=$stage
while read -r name digest; do
    from=$(at "$current")
    to=$area
    if [ "$current" = semantics ]; then to=$area/parent; fi
    parent=$(packet_unpack "$from/$name.zip" "$digest" "$to")
    jq --arg name "$name" --arg path "$parent" '.[$name] = $path' "$work/paths" >"$work/next"
    mv "$work/next" "$work/paths"
    case " $stages " in
        *" $current "*)
            sorted "$parent/sources.json" >"$work/before"
            sorted "$from/sources.json" >"$work/after"
            packet_record "$packets" sources "$current" "$manifest" "$work/before" "$work/after" "$from/$name-task-list.md"
            echo ;;
    esac
    current=$name
done <"$work/chain"

# Rebuild the coverage table of a stage from authenticated records.
effect_inventory() {
    effects=$(packet_reader effect_index)
    set --
    count=$(json_number '.effects | length' "$pins")
    n=0
    while [ "$n" -lt "$count" ]; do
        row=$(jq -r --argjson n "$n" '.effects[$n] | "e_stage=\(.[0] | @sh) e_path=\(.[1] | @sh)
            e_pin=\(.[2] | @sh) e_first=\(.[3] | @sh) e_second=\(.[4] | @sh)"' "$pins")
        eval "$row"
        dir=$(at "$e_stage")/$e_path
        packet_checked "$rows" folder "$dir" "$e_pin" 16777216
        set -- "$@" "$dir/$e_first.json" "$dir/$e_second.json"
        n=$((n + 1))
    done
    "$effects" "$@" >"$work/logs/effects"
    n=$(awk '/^$/ { print NR; exit }' "$work/logs/effects")
    [ -n "$n" ] || packet_die 'missing effect inventory'
    head -n "$((n - 1))" "$work/logs/effects" >&3
    tail -n "+$((n + 1))" "$work/logs/effects"
}
inventory() {
    own=$(at "$now")
    case $now in
        effects) effect_inventory ;;
        integrated) packet_record "$packets" inventory integrated "$manifest" "$(at effects)/targets.csv" ;;
        concrete)
            packet_record "$rows" file "$(at integrated)" targets.csv 2097152 "$(jq -r .prior "$pins")" >"$work/logs/prior.csv"
            packet_record "$packets" inventory concrete "$manifest" "$work/logs/prior.csv" "$own/scalar/targets.json" \
                "$own/vector/targets.json" "$own/replay/inventory.json" "$own/replay/independent.txt" \
                "$own/supplement/independent.txt" ;;
        closure)
            previous=$(at concrete)
            packet_checked "$rows" folder "$own/execution" "$(jq -r .execution "$pins")" 8388608 bank.txt memory.txt verdicts.txt
            packet_record "$packets" inventory closure "$manifest" "$previous/targets.csv" "$own/execution/report.json" \
                "$own/execution/bank.txt" "$own/execution/memory.txt" "$own/execution/verdicts.txt" \
                "$previous/replay/c-memory.txt" "$previous/supplement/c-memory.txt" ;;
        *) packet_die 'unexpected inventory' ;;
    esac
}
step() {
    case $1 in
        :coverage)
            own=$(at "$now")
            inventory 3>&1 >"$work/logs/$now.csv"
            cmp -s "$work/logs/$now.csv" "$own/targets.csv" || packet_die "changed $now coverage" ;;
        :memo) packet_record "$rows" file "$(at "$now")" z3_problems 8388608 "$(jq -r .memo "$pins")" >/dev/null ;;
        :copy)
            [ ! -e "$3" ] || packet_die "refusing to replace $3"
            mkdir -p "$(dirname "$3")"
            cp -RL "$2" "$3" ;;
        :regressions)
            own=$(at "$now")
            packet_checked "$rows" inputs "$here/packet_records/pins.json" "$own"
            packet_tool "$proofs/loop_cut.sh"
            packet_tool "$proofs/loop_initialization.sh" --archive "$own/loop/masks"
            packet_record "$rows" release "$here/packet_records/pins.json" "$own" "$root" ;;
        *) packet_tool "$@" ;;
    esac
}
case " $stages " in *' effects '*) effects=$(packet_reader effect_index) ;; esac
for now in $stages; do
    jq --argjson jobs "$jobs" '. + {jobs:$jobs}' "$work/paths" >"$work/bindings"
    packet_record "$packets" schedule "$now" "$manifest" "$here/packets/$now.json" "$work/bindings" >"$work/plan"
    packet_jobs "$work/plan" "$jobs" step
done
jq -r --arg s "$stage" '.[$s].summary' "$manifest"
packet_done
