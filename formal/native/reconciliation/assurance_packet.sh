#!/bin/sh
# Authenticate the assurance evidence without running archived code. The
# packet holds the previous one and the original text of every file that has
# changed since. The checks of this checkout run on both. The previous
# verifier then runs in a copy of the tree with those originals put back.
# The ledger check builds its native reader. Lean and solvers are not used.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd -- "$here/../../.." && pwd -P)
pins=$here/assurance_pins.json
sources=$here/packet_records/pins.json
semantics=$(jq -er .semantics "$sources")
usage() { echo 'usage: assurance_packet.sh [--jobs 1..4] PACKET'; }
bad() { usage >&2; printf 'assurance_packet.sh: %s\n' "$*" >&2; exit 2; }
jobs=1
folder=
while [ "$#" -gt 0 ]; do
    case $1 in
        -h|--help) usage; exit 0 ;;
        --jobs=*) jobs=${1#*=} ;;
        --jobs) [ "$#" -gt 1 ] || bad '--jobs needs a value'; jobs=$2; shift ;;
        -?*) bad "unknown option $1" ;;
        *) [ -z "$folder" ] && [ -n "$1" ] || bad 'expected one packet folder'; folder=$1 ;;
    esac
    shift
done
[ -n "$folder" ] || bad 'expected one packet folder'
case $jobs in [1-4]) ;; *) bad 'expected --jobs 1 to 4' ;; esac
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

# Lay the nested packets out as the sibling folders that the drivers expect.
evidence=$work/evidence
before=$(packet_unpack "$folder/semantics.zip" "$semantics" "$evidence")
packet_record "$rows" current "$sources" "$folder" "$before" "$root"
packet_record "$packets" parents semantics "$here/packets/manifest.json" >"$work/parents"
jq -r '.[] | .[0] + " " + .[1]' "$work/parents" >"$work/chain"
at=$before
while read -r name digest; do
    at=$(packet_unpack "$at/$name.zip" "$digest" "$evidence")
done <"$work/chain"
packet_checked "$rows" reports "$pins" "$folder"

# The build products that the runtime repair compares with recorded hashes.
sail=$evidence/qualification-sail-20261221
arm=$sail/inputs/new/arm-v9.4-a/src
stage=$evidence/armv9-policy-20261222
model=$stage/armv9.c
[ ! -e "$stage" ] || packet_die "refusing to replace $stage"
mkdir -p "$stage/lib"
cp "$folder/policy/sail.c" "$stage/lib/sail.c"
gzip -dc <"$folder/bodies/armv9.c.gz" >"$model"
gzip -dc <"$folder/policy/armv9.gz" >"$stage/armv9"
gzip -dc <"$folder/policy/armv9.o.gz" >"$stage/armv9.o"
packet_tool "$here/semantics_bodies" --semantics "$before" --model "$model" --sail "$arm" --archive "$folder/bodies"
packet_tool "$here/semantics_flags" --semantics "$before" --integrated "$evidence/qualification-integrated-20261222" \
    --packet "$sail" --arm "$evidence/qualification-dispatch-20261221/arm64" --model "$model" \
    --sail "$arm" --runtime "$folder/runtime-replay" --archive "$folder/flags"
packet_tool "$here/semantics_threaded" --bodies "$folder/bodies" --archive "$folder/threaded"
packet_tool "$here/runtime_repair" --evidence "$evidence" --archive "$folder/runtime-repair"
packet_tool "$here/runtime_replay_packet" --evidence "$evidence" --archive "$folder/runtime-replay"
rm -rf "$stage"

# Each published S1 report keeps its name. The driver may have another one.
jq -r '.core[]' "$pins" >"$work/core"
while read -r name; do
    case $name in
        data_loan) packet_tool "$s1/data_call.sh" --family loans --archive "$folder/$name" ;;
        data_slice) packet_tool "$s1/data_call.sh" --family slices --archive "$folder/$name" ;;
        data_vec) packet_tool "$s1/data_call.sh" --family vectors --archive "$folder/$name" ;;
        data_cert) packet_tool "$s1/data_cert.sh" --historical-kernel --archive "$folder/$name" ;;
        *) packet_tool "$s1/$name" --archive "$folder/$name" ;;
    esac
done <"$work/core"
(cd "$root" && formal/ledger/ledger.sh)
packet_record "$rows" assurance "$pins" "$folder" "$before" "$root" "$here/packet_records/commands.json"
packet_record "$rows" real "$pins" "$folder" "$s1"

# Run the parent verifier, unchanged, in the tree that it was written for.
rm -rf "$evidence"
before=$(packet_unpack "$folder/semantics.zip" "$semantics" "$work/parent")
tree=$work/previous
mkdir "$tree"
(
    cd "$root" || exit 1
    tar -cf - --exclude .git --exclude target --exclude .lake --exclude site \
        --exclude __pycache__ --exclude node_modules --exclude ./libraries/norito \
        --exclude ./libraries/sha2 --exclude ./libraries/simdutf8 . || : >"$work/incomplete"
) | tar -xf - -C "$tree"
[ ! -e "$work/incomplete" ] || packet_die 'cannot copy the checkout'
cp -R "$folder/superseded/." "$tree/"
packet_record "$rows" restored "$before" "$tree"
# The parent packet names its verifier. An older one names the Python driver.
driver=formal/native/reconciliation/semantics_packet
kind=py
shell_driver=$(jq --arg name "$driver.sh" '.source_files | has($name)' "$before/sources.json")
case $shell_driver in true) kind=sh ;; false) ;; *) packet_die 'cannot find the parent verifier' ;; esac
(
    cd "$tree" || exit 1
    set -- PATH="${PATH:-}" TMPDIR="$work"
    if [ -n "${KAMOTSU:-}" ]; then set -- "$@" KAMOTSU="$KAMOTSU"; fi
    if [ -n "${PYTHON:-}" ]; then set -- "$@" PYTHON="$PYTHON"; fi
    if [ $kind = sh ]; then
        env -i "$@" sh "$tree/$driver.sh" "$before" --jobs "$jobs"
    else
        env -i "$@" "${PYTHON:-python3.12}" -OBS "$tree/$driver.py" "$before" --jobs "$jobs"
    fi
) || packet_die 'the parent packet no longer verifies'
echo 'Verified the refinement, body, runtime and Core proofs, the validator repair and the previous packet. Assurance S0.'
packet_done
