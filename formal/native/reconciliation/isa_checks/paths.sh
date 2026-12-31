#!/bin/sh
# usage: paths.sh Z3 TOOLS IMAGE PROOF [--cadical FILE] [--timeout SECONDS]
# Follow every path of the batch in the linked image with the native
# effects and prove the claims of the source proof at each cut. PROOF
# holds one certificate for each of the 60 paths. --cadical writes them to
# the new directory PROOF and checks them. PATH_CONTROLS, PATH_ENTER,
# MAKOTO_RUP_CHECK and MAKOTO_STREAM_RUP name the built programs of
# path_evidence.sh. The report goes to standard output.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
usage() {
    echo 'usage: paths.sh Z3 TOOLS IMAGE PROOF [--cadical FILE] [--timeout SECONDS]' >&2
    exit 2
}
[ "$#" -ge 4 ] || usage
z3=$(command -v "$1")
tools=$(CDPATH='' cd -- "$2" && pwd)
image=$3 proof=$4
shift 4
cadical='' timeout=600
while [ "$#" -gt 0 ]; do
    [ "$#" -ge 2 ] || usage
    case $1 in
        --cadical) cadical=$(command -v "$2") ;;
        --timeout) timeout=$2 ;;
        *) usage ;;
    esac
    shift 2
done
case $timeout in ''|*[!0-9]*|?????*) echo 'invalid timeout' >&2; exit 1 ;; esac
if [ "$timeout" -lt 1 ] || [ "$timeout" -gt 3600 ]; then echo 'invalid timeout' >&2; exit 1; fi
: "${PATH_CONTROLS:?set PATH_CONTROLS to the built path_controls}"
export PATH_CONTROLS
. "$here/observe.sh"
dir=$(mktemp -d "${TMPDIR:-/tmp}/isa-paths.XXXXXXXX")
finished=
trap 'status=$?; rm -rf "$dir"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
cat "$image" >"$dir/image"
(cd "$dir" && bodies image)
if [ -n "$cadical" ]; then mkdir "$proof"; fi
if [ ! -d "$proof" ] || [ -h "$proof" ]; then echo 'invalid proof directory' >&2; exit 1; fi
proof=$(CDPATH='' cd -- "$proof" && pwd)
cd "$dir"

# path_schedule chooses the paths from the destinations and matches the
# terms of the selector sum with the 256 pairs of neighbors.
reader edges.json symbolic_batch edges batch
reader plan.json path_schedule plan edges.json
session symbolic_batch selector terms.json batch plan.json
reader order.json path_schedule pairs terms.json
session symbolic_batch replay graphs.json batch plan.json order.json
jq -r '.[][2]' plan.json >labels
: >receipts
while read -r label; do
    jq -c --arg label "$label" '.[$label][:1]' graphs.json >graph.json
    reader problem.cnf symbolic_circuit expression paths graph.json
    echo "Checking $label" >&2
    certificate "$proof/$label" "$timeout"
    jq -c --arg label "$label" '[$label] + .' receipt.json >>receipts
done <labels
jq -cs . receipts >receipts.json
reader report.json path_schedule report edges.json receipts.json
inventory "$proof" labels
image=$(digest image)
batch=$(digest batch)
jq --arg image "$image" --arg batch "$batch" \
    '. + {image_sha256: $image, batch_sha256: $batch}' report.json
finished=yes
