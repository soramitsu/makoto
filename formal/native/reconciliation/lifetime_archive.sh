#!/usr/bin/env bash
# Read a retained proof series with local Makoto checks and independent
# probes. The default stage is lifetime. Earlier stages accept their
# original rebuild and observation paths. No executable or recipe is read
# from the archive.
set -euo pipefail
# Outside POSIX mode bash clears errexit inside a command substitution.
[ -z "${BASH_VERSION:-}" ] || set -o posix
# shellcheck source=reservation_host.sh
source "$(dirname "$0")/reservation_host.sh"
usage() {
    cat <<'TEXT'
usage: lifetime_archive.sh --archive DIR [--stage STAGE] [--independent]
       [--rebuilt DIR] [--observed PATH] [--generator FILE] [--replay FILE]
       [--compiled FILE] [--drops FILE]
       lifetime_archive.sh --archive DIR --stage STAGE --controls
STAGE is capture, seed, projection, boundary, refill, push, bridge or lifetime.
TEXT
}
invalid() {
    usage >&2
    if [[ ${1:-} ]]; then echo "lifetime_archive.sh: error: $1" >&2; fi
    exit 2
}
# In POSIX mode echo expands backslashes, so data goes through printf.
die() { printf '%s\n' "$1" >&2; exit 1; }
stage=lifetime archive='' independent=0 controls=0
rebuilt='' observed='' generator='' replay='' compiled='' drops=''
while (( $# )); do
    case $1 in
        -h|--help) usage; exit 0 ;;
        --independent) independent=1; shift; continue ;;
        --controls) controls=1; shift; continue ;;
        --*=*) set -- "${1%%=*}" "${1#*=}" "${@:2}" ;;
    esac
    [[ $# -ge 2 && $2 && $2 != --* ]] || invalid
    case $1 in
        --stage) stage=$2 ;;
        --archive) archive=$2 ;;
        --rebuilt) rebuilt=$2 ;;
        --observed) observed=$2 ;;
        --generator) generator=$2 ;;
        --replay) replay=$2 ;;
        --compiled) compiled=$2 ;;
        --drops) drops=$2 ;;
        *) invalid ;;
    esac
    shift 2
done
[[ $archive ]] || invalid
rank() {
    case $1 in
        capture) echo 0 ;; seed) echo 1 ;; projection) echo 2 ;; boundary) echo 3 ;;
        refill) echo 4 ;; push) echo 5 ;; bridge) echo 6 ;; lifetime) echo 7 ;;
        *) return 1 ;;
    esac
}
level=$(rank "$stage") || invalid
if (( controls )); then
    # The controls always read the retained seeds.
    independent=0
    [[ $stage != projection && $stage != lifetime ]] ||
        invalid '--controls requires --stage capture, seed, boundary, refill, push or bridge'
else
    [[ ! $replay || $level -ge 4 ]] || invalid '--replay requires stage refill or later'
    [[ ! $generator || $level -ge 5 ]] || invalid '--generator requires stage push or later'
    [[ ! $compiled || $level -ge 6 ]] || invalid '--compiled requires stage bridge or later'
    [[ ! $drops || $level -ge 7 ]] || invalid '--drops requires stage lifetime or later'
    (( ! independent || level < 2 )) || invalid '--independent requires capture or seed'
fi

reservation_init
# Bash 3.2 leaves an EXIT trap with status 0 after a failed ${name:?}.
# Only a run that reaches its end may report success.
finished=
trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
run=caller/arm/validation/delta-run
bench=$here/../../../crates/makoto-cgen/benchmarks/reconciliation
series=$here/proof_series
plan=$series/modules.json
pins=$series/archives.json

# Build each reader once. The image and probe hosts use the same names.
reader() {
    local built
    if [[ ! ${!1:-} ]]; then
        built=$(build_reader "$2")
        printf -v "$1" '%s' "$built"
    fi
    export "${1?}"
}
reader ARCHIVE_REPLAY archive_replay
reader PROOF_SERIES proof_series
check=archive_check
# A value of the wrong type or a missing member has no text of its own.
# A check without an answer is refused too. Only a text can be empty, and
# then its JSON form says so.
archive_check() {
    if "$ARCHIVE_REPLAY" "$@" >"$work/told" 2>"$work/refusal"; then
        if [[ ! -s $work/told && $1 == text ]]; then
            if "$ARCHIVE_REPLAY" select "$2" "$3" >"$work/told" 2>"$work/refusal" &&
                [[ $(cat "$work/told") == '""' ]]; then return 0; fi
            : >"$work/told"
        fi
        if [[ -s $work/told ]]; then cat "$work/told"; return; fi
    fi
    if [[ -s $work/refusal ]]; then cat "$work/refusal" >&2; else echo 'invalid archive data' >&2; fi
    return 1
}

# Give the refusal of a host, or a fixed one when it is silent.
failed() {
    if [[ -s $work/guard ]]; then cat "$work/guard" >&2; else echo "$1" >&2; fi
    return 1
}
# Run a host. Its report cannot be empty.
guard() {
    local reason=$1
    shift
    if "$@" >"$work/guarded" 2>"$work/guard" && [[ -s $work/guarded ]]; then cat "$work/guarded"
    else failed "$reason"
    fi
}
# Run a native reader. A silent refusal has the wording of the launcher.
ask() {
    if ! "$@" >"$work/answer" 2>"$work/reason" || [[ ! -s $work/answer ]]; then
        if [[ -s $work/reason ]]; then cat "$work/reason" >&2; else echo 'invalid Core inputs' >&2; fi
        return 1
    fi
    cat "$work/answer"
}
# Only a difference is a refusal. A comparison that did not take place is
# a failed run.
same() {
    local status=0
    cmp -s "$1" "$2" || status=$?
    case $status in
        0) ;;
        1) die "$3" ;;
        *) die "cannot compare $(basename "$1")" ;;
    esac
}
# Check the record of a local driver run that repeated a retained report. The
# probe writes it only after the driver has reproduced the transcript behind
# that report with the pinned kernel object. For the capture stage that
# excludes the layout and capacity numbers of the retired Rust caller.
repeated() {
    local record=$1 report=$2 reason=$3
    # Only the check may refuse. A missing file is a failed run.
    [[ -f $record && -f $report ]] || die "cannot read $(basename "$record")"
    if [[ ! -s $work/tools ]]; then
        reader CAPTURE_ROWS capture_rows
        ask "$CAPTURE_ROWS" metadata >"$work/tools" || return 1
    fi
    if "$check" repeated "$record" "$report" "$work/tools" 2>"$work/unlike"; then return; fi
    [[ $(cat "$work/unlike") == 'different fresh record' ]] || { cat "$work/unlike" >&2; return 1; }
    die "$reason"
}
# A retained report must have the bytes of the regenerated record.
compare() {
    "$check" pretty "$2" >"$work/pretty"
    same "$1" "$work/pretty" "changed data in $(basename "$1")"
}
value() { "$check" select "$1" "$2"; }
size() {
    local total
    total=$("$check" size "$1" "$2") || return 1
    [[ $total =~ ^[0-9]+$ ]] || { echo 'invalid archive data' >&2; return 1; }
    echo "$total"
}
# Some checks only confirm how many things they compared.
agreed() {
    local count=$1 told
    shift
    told=$("$check" "$@") || return 1
    [[ $told == "$count" ]] || { echo 'invalid archive data' >&2; return 1; }
}
digest() {
    if command -v sha256sum >/dev/null; then sha256sum <"$1" | cut -c1-64
    else shasum -a 256 <"$1" | cut -c1-64
    fi
}
answer() { if [[ $1 ]]; then echo true; else echo false; fi; }
inventory() {
    reader BASELINE_CHECKS baseline_checks
    ask "$BASELINE_CHECKS" archive-tree "$1" "$1"
}
compare_proofs() {
    reader STACK_CHECKS stack_checks
    ask "$STACK_CHECKS" archive-rebuild "$1" "$2"
}

# The linked images and the measured image have separate decoders.
image_readers() {
    case $1 in
        projection) return ;;
        capture|seed) reader MEASURED_CODE measured_code ;;
        *) reader BOUNDARY_BINDINGS boundary_bindings ;;
    esac
    reader MAKOTO_IMAGE_READER image
    case $1/$2 in
        capture/yes) reader CAPTURE_ROWS capture_rows ;;
        boundary/no) reader BOUNDED_WORDS bounded_words; reader TIMED_CLOSURE timed_closure ;;
        lifetime/*) reader ACQUIRE_WORDS acquire_words; reader LIFETIME_WORDS lifetime_words ;;
    esac
}
image_record() {
    local at=$1 path=$2 changes=${3:-no}
    image_readers "$at" "$changes"
    case $at in
        capture|seed) set -- "$here/measured_image.sh" "$at" --run "$path" ;;
        boundary|refill|push|bridge|lifetime) set -- "$here/${at}_image.sh" --image "$path" ;;
        *) die 'unknown linked image stage' ;;
    esac
    if [[ $changes == yes ]]; then set -- "$@" --controls; fi
    guard 'invalid image' bash "$@" >"$work/image-record" || return 1
    if [[ $changes == yes && $at != capture && $at != boundary ]]; then
        value "$work/image-record" /controls
    else
        cat "$work/image-record"
    fi
}
# Regenerate the sources and the machine record in a new directory.
generated() {
    local at=$1 image=$2 previous=$3 dest=$4
    image_readers "$at" no
    set -- --emit --stage "$at" --archive "$previous" --output "$dest"
    if [[ $image ]]; then set -- "$@" --image "$image"; fi
    # This host has no report. It writes two files.
    if ! bash "$here/projection_verify.sh" "$@" >/dev/null 2>"$work/guard" ||
        [[ ! -s $dest/sources || ! -s $dest/machine ]]; then
        failed 'invalid proof observations'
    fi
}
proof_record() {
    local at=$1 previous=$2 out=$3 dir=$4
    if ! ask "$PROOF_SERIES" inspect "$at" "$plan" "$previous/proof" "$out" "$dir/sources" "$dir/machine" \
            2>"$work/inspect"; then
        printf '%s report: %s\n' "$at" "$(cat "$work/inspect")" >&2
        return 1
    fi
}
# extension STAGE PREVIOUS PROOF PRIOR IMAGE DIR regenerates one stage,
# checks its proof and writes the coverage, machine and image controls.
extension() {
    local at=$1 previous=$2 out=$3 prior=$4 image=$5 dir=$6
    mkdir "$dir"
    generated "$at" "$image" "$previous" "$dir/inputs"
    cp "$dir/inputs/sources" "$dir/inputs/machine" "$dir/"
    if [[ $at == capture || $at == seed ]]; then
        inventory "$previous/proof" >"$dir/inherited"
        inventory "$out" >"$dir/files"
        "$check" inventory "$at" "$dir/inherited" "$dir/files" "$dir/sources" >/dev/null
    fi
    proof_record "$at" "$previous" "$out" "$dir" >"$dir/record"
    compare "$out/$at-report.json" "$dir/record"
    case $at in
        refill|push|bridge|lifetime) image_record "$at" "$image" yes >"$dir/controls" ;;
        *) printf null >"$dir/controls" ;;
    esac
    "$check" request "$at" "$pins" "$prior" "$dir/record" "$dir/machine" "$dir/controls" >"$dir/request"
    ask "$PROOF_SERIES" coverage "$at" "$dir/request" >"$dir/coverage"
}

observer() {
    local at=$1 source=$2
    shift 2
    reader CAPTURE_ROWS capture_rows
    reader PROJECTION_INPUTS projection_inputs
    case $at in
        boundary) reader BOUNDARY_WORDS boundary_words ;;
        bridge) reader BRIDGE_CALLS bridge_calls; reader MAKOTO_IMAGE_READER image ;;
        lifetime) reader LIFETIME_EVENTS lifetime_events ;;
    esac
    guard "invalid $at observation" bash "$here/${at}_probe.sh" --run "$source" "$@"
}
measured() {
    local at=$1 source=$2 path=$3 mode=$4
    if [[ $at == seed ]]; then
        reader MAKOTO_IMAGE_READER image
        reader SEED_WORDS seed_words
    else
        reader CAPTURE_ROWS capture_rows
    fi
    set -- --run "$source" --report "$path" "--$mode"
    if (( independent )); then set -- "$@" --independent; fi
    guard "invalid $at probe" bash "$here/${at}_probe.sh" "$@"
}

capture_observation() {
    local previous=$1 path=$2 fresh=$3 dir=$4
    measured capture "$previous/$run" "$path" checked >"$dir/data"
    compare "$path" "$dir/data"
    "$check" observation capture "$dir/data" "$(answer "${independent#0}")" "$(answer "$fresh")" >"$dir/observed"
    if [[ $fresh ]]; then repeated "$fresh" "$path" 'different fresh probe' >"$dir/fresh"; fi
}
seed_observation() {
    local previous=$1 path=$2 prior=$3 fresh=$4 dir=$5
    "$check" measured seed "$dir/machine" "$prior" >"$dir/driver"
    measured seed "$previous/stack/$run" "$path" checked >"$dir/data"
    "$check" pretty "$dir/data" >"$work/pretty"
    same "$work/pretty" "$path" 'noncanonical generator report'
    value "$prior" /observation >"$dir/earlier"
    "$check" observation seed "$dir/data" "$dir/driver" "$dir/earlier" \
        "$(answer "${independent#0}")" "$(answer "$fresh")" >"$dir/observed"
    if [[ $fresh ]]; then
        reader SEED_WORDS seed_words
        ask "$SEED_WORDS" reproduces "$path" "$fresh" >"$dir/fresh"
        [[ $(cat "$dir/fresh") == true ]] || die 'different fresh generator observation'
    fi
}
# The projection study keeps its own reader next to the benchmark.
study() {
    local root=$1 prior=$2 fresh=$3 dir=$4
    reply "${PYTHON:-python3.12}" -OB "$bench/projection.py" --run "$root/seeded/capture/stack/$run" \
        --replay "$root/study" --pairs 40 >"$dir/replayed"
    tail -n +2 "$dir/replayed" >"$dir/clocks"
    value "$prior" /observation >"$dir/source"
    "$check" observation projection "$root/study/observation.json" "$dir/source" "$dir/clocks" \
        "$(answer "$fresh")" >"$dir/observed"
    if [[ $fresh ]]; then
        repeated "$fresh/observation.json" "$root/study/observation.json" \
            'different fresh projection observation' >"$dir/fresh"
    fi
}
boundary_observation() {
    local previous=$1 seen=$2 out=$3
    inventory "$seen" >"$work/seen"
    agreed 3 files "$work/seen"
    observer boundary "$previous/seeded/capture/stack/$run" --expected >"$work/expected"
    "$check" pretty "$work/expected" >"$work/pretty"
    same "$seen/allocation.json" "$work/pretty" 'changed allocation report'
    same "$seen/observation.json" "$previous/study/observation.json" 'different projection observation'
    "$check" observation boundary "$work/expected" "$work/seen" >"$out"
}
interpreter() {
    reader REFILL_WORDS refill_words
    ask "$REFILL_WORDS" "$@"
}
packed() {
    if [[ ${2:-} == push ]]; then interpreter push-inputs "$1" "$here/push_probe.mkt" >/dev/null; fi
    interpreter inputs "$1" "$here/refill_probe.mkt" >/dev/null
}
refill_observation() {
    local boundary=$1 machine=$2 path=$3 fresh=$4
    packed "$machine"
    "$check" pretty "$path" >"$work/pretty"
    same "$work/pretty" "$path" 'noncanonical refill observation'
    # The seeded capture stores an array of receipts. Physical bytes in
    # the reused slot can differ. Compare the logical observations.
    set -- "$path" "$boundary/projection/seeded/probe.json" "$boundary/observed/observation.json"
    if [[ $fresh ]]; then interpreter archive-fresh "$@" "$fresh"; else interpreter archive "$@"; fi
}
push_observation() {
    local refill=$1 machine=$2 path=$3 fresh=$4
    "$check" inputs "$refill/proof/refill-report.json" "$machine" >"$work/packed"
    packed "$work/packed" push
    value "$machine" /paths >"$work/paths"
    set -- "$path" "$refill/replay.json" "$work/paths"
    if [[ $fresh ]]; then interpreter push-archive-fresh "$@" "$fresh"; else interpreter push-archive "$@"; fi
}
bridge_observation() {
    local root=$1 machine=$2 fresh=$3 hash
    local source=$root/push/refill/boundary/projection/seeded/capture/stack/$run
    observer bridge "$source" --report "$root/bridge.json" --checked >"$work/calls"
    "$check" pretty "$work/calls" >"$work/pretty"
    same "$root/bridge.json" "$work/pretty" 'changed bridge report'
    if [[ $fresh ]]; then
        repeated "$fresh" "$root/bridge.json" 'different compiled observation' >"$work/repeat"
    fi
    agreed 1 relocations "$work/calls" "$machine"
    observer bridge "$source" --report "$root/bridge.json" --labels >"$work/labels"
    # An argument or a comparison would lose the status of a substitution.
    hash=$(digest "$root/bridge.json")
    "$check" observation bridge "$work/calls" "$work/labels" "$hash" "$(answer "$fresh")"
}
lifetime_observation() {
    local root=$1 fresh=$2 hash
    local source=$root/bridge/push/refill/boundary/projection/seeded/capture/stack/$run
    observer lifetime "$source" --report "$root/lifetime.json" --checked >"$work/events"
    "$check" pretty "$work/events" >"$work/pretty"
    same "$root/lifetime.json" "$work/pretty" 'changed lifetime report'
    if [[ $fresh ]]; then
        repeated "$fresh" "$root/lifetime.json" 'different release observation' >"$work/repeat"
    fi
    observer lifetime "$source" --report "$root/lifetime.json" --labels >"$work/labels"
    hash=$(digest "$root/lifetime.json")
    "$check" observation lifetime "$work/events" "$work/labels" "$hash" "$(answer "$fresh")"
}

# The image under test belongs to the retained boundary qualification.
linked_image() {
    case $1 in
        boundary) printf '%s\n' "$2/observed/project" ;;
        refill) printf '%s\n' "$2/boundary/observed/project" ;;
        push) printf '%s\n' "$2/refill/boundary/observed/project" ;;
        bridge) printf '%s\n' "$2/push/refill/boundary/observed/project" ;;
        lifetime) printf '%s\n' "$2/bridge/push/refill/boundary/observed/project" ;;
    esac
}
parent() {
    case $1 in
        capture) echo stack ;; seed) echo capture ;; projection) echo seeded ;; boundary) echo projection ;;
        refill) echo boundary ;; push) echo refill ;; bridge) echo push ;; lifetime) echo bridge ;;
    esac
}

qualify() {
    local at=$1 folder=$2 count=$3 prior=$4
    local previous out dir image='' fresh='' members='' extra='' renewed='' supplied=''
    previous=$folder/$(parent "$at")
    out=$folder/proof
    dir=$work/stage-$at
    image=$(linked_image "$at" "$folder")
    extension "$at" "$previous" "$out" "$prior" "$image" "$dir"
    if [[ $at == "$stage" ]]; then fresh=$observed; fi
    printf null >"$dir/observed"
    case $at in
        capture) capture_observation "$previous" "$folder/probe.json" "$fresh" "$dir" ;;
        seed) seed_observation "$previous" "$folder/probe.json" "$prior" "$fresh" "$dir" ;;
        projection)
            study "$folder" "$prior" "$fresh" "$dir"
            extra=",\"load\":$(cat "$folder/load.json")" ;;
        boundary)
            boundary_observation "$previous" "$folder/observed" "$dir/observed"
            if [[ $observed ]]; then
                inventory "$observed" >"$work/seen"
                "$check" names "$work/seen" . >"$work/names"
                sort "$work/names" >"$work/found"
                printf '%s\n' allocation.json observation.json >"$work/wanted"
                same "$work/found" "$work/wanted" 'reconciliation fresh observation files changed'
                for name in allocation observation; do
                    renewed=$(repeated "$observed/$name.json" "$folder/observed/$name.json" "different fresh $name")
                    members=$members${members:+,}\"$name\":$renewed
                done
                members=,\"fresh\":{$members}
            fi ;;
        refill)
            if [[ $stage == refill ]]; then supplied=$replay; else supplied=$generator; fi
            refill_observation "$previous" "$dir/machine" "$folder/replay.json" "$supplied" >"$dir/observed" ;;
        push)
            agreed 4 helper "$dir/machine" "$previous/proof/boundary-report.json"
            push_observation "$previous" "$dir/machine" "$folder/push.json" "$replay" >"$dir/observed" ;;
        bridge) bridge_observation "$folder" "$dir/machine" "$compiled" >"$dir/observed" ;;
        lifetime) lifetime_observation "$folder" "$drops" >"$dir/observed" ;;
    esac
    if [[ $at == refill || $at == push || $at == bridge || $at == lifetime ]]; then
        members=$members,\"controls\":$(cat "$dir/controls")
    fi
    if [[ $at == "$stage" && $rebuilt ]]; then
        if [[ $at == lifetime ]]; then
            local trusted held
            trusted=$(cd "$rebuilt" && pwd -P)
            held=$(cd "$folder" && pwd -P)
            case $trusted/ in "$held"/*) die 'supply a trusted rebuild outside the archive' ;; esac
        fi
        local copies
        copies=$(compare_proofs "$out" "$rebuilt")
        if [[ $image ]]; then members=$members,\"identical_rebuild_files\":$copies
        else extra=$extra,\"result\":{\"identical_rebuild_files\":$copies}
        fi
    fi
    printf '{"files":%s,"current":{%s}%s}' "$count" "${members#,}" "$extra" >"$dir/extra"
    "$check" summary "$at" "$pins" "$prior" "$dir/coverage" "$dir/machine" "$dir/observed" "$dir/extra" \
        >"$dir/result"
}

replay_series() {
    local at name folder prior
    # Check every fingerprint, newest first, before reading any proof.
    ask "$PROOF_SERIES" route "$stage" "$plan" >"$work/route"
    reader STACK_CHECKS stack_checks
    at=$stage folder=$archive
    : >"$work/pending"
    while [[ $at != stack ]]; do
        ask "$STACK_CHECKS" archive-identity "$folder" >"$work/identity"
        "$check" identity "$at" "$pins" "$work/identity" >"$work/count"
        printf '%s\n' "$folder" >"$work/folder-$at"
        { printf '%s %s\n' "$at" "$(cat "$work/count")"; cat "$work/pending"; } >"$work/listed"
        mv "$work/listed" "$work/pending"
        name=$(parent "$at")
        folder=$folder/$name
        at=$name
        if [[ $at == seeded ]]; then at=seed; fi
    done
    cut -d ' ' -f 1 "$work/route" >"$work/planned"
    cut -d ' ' -f 1 "$work/pending" | cmp -s - "$work/planned" || die 'different stage route'
    set -- --archive "$folder"
    if (( independent )); then set -- "$@" --independent; fi
    guard 'invalid stack archive' env PYTHON="${PYTHON:-python3.12}" bash "$here/stack_archive.sh" "$@" \
        >"$work/stack"
    prior=$work/stack
    while read -r at count <&3; do
        qualify "$at" "$(cat "$work/folder-$at")" "$count" "$prior"
        prior=$work/stage-$at/result
    done 3<"$work/pending"
    "$check" pretty "$prior"
}

# A control must fail for the stated reason, with nothing accepted.
reject() {
    local reason=$1 status
    shift
    # Keep errexit active inside the trial. A condition would disable it.
    set +e
    ( set -e; "$@" ) >"$work/accepted" 2>"$work/refused"
    status=$?
    set -e
    (( status )) || die "accepted a change to $reason"
    grep -Fq -- "$reason" "$work/refused" ||
        die "unexpected failure for $reason: $(cat "$work/refused")"
}
# Replace one file of a private copy, require the refusal and restore it.
changed_file() {
    local path=$1 data=$2 label=$3 reason=$4
    shift 4
    ! cmp -s "$path" "$data" || die "no-op control $(basename "$path")"
    cp "$path" "$work/kept"
    cat "$data" >"$path"
    reject "$reason" "$@"
    cat "$work/kept" >"$path"
    printf '%s\n' "$label" >>"$work/tested"
}
padded() { cat "$1"; printf ' '; }
reader_edits() {
    local tree=$1 total=$2 reason=$3 incomplete=$4 n name label
    shift 4
    n=$(size "$work/edits" .)
    [[ $n == "$total" ]] || die "$incomplete"
    for ((n=0;n<total;n++)); do
        name=$("$check" text "$work/edits" "/$n/0")
        label=$("$check" text "$work/edits" "/$n/1")
        [[ $name && $name != */* && $name != . && $name != .. ]] || die 'unexpected mutation path'
        "$check" text "$work/edits" "/$n/2" >"$work/edited"
        changed_file "$tree/$name" "$work/edited" "$label" "$reason" "$@"
    done
}
inspect_copy() { proof_record "$1" "$2" "$3" "$4"; }
recheck() {
    inspect_copy "$1" "$2" "$3" "$4" >"$work/again" || return 1
    compare "$3/$1-report.json" "$work/again"
}
renewed_extension() {
    rm -rf "$work/again-$1"
    extension "$1" "$2" "$3" "$4" '' "$work/again-$1"
}

capture_controls() {
    local previous=$archive/stack out=$archive/proof prior=$work/prior dir=$work/capture name found
    local source=$previous/$run copy=$work/measured tree=$work/proof
    printf '{"combined":{"modules":78,"reports":290}}' >"$prior"
    extension capture "$previous" "$out" "$prior" '' "$dir"
    found=$("$check" sum "$dir/machine" /rejected_bits)
    [[ $found == 8288 ]] || die 'instruction edit coverage'
    image_record capture "$source" yes >"$work/images"
    found=$(size "$work/images" .)
    [[ $found == 8 ]] || die 'driver image mutations'
    : >"$work/tested"
    mkdir "$copy"
    "$check" names "$dir/machine" /files >"$work/names"
    echo manifest.json >>"$work/names"
    while IFS= read -r name <&3; do
        [[ $name && $name != */* ]] || die 'unexpected measured file'
        cp "$source/$name" "$copy/$name"
    done 3<"$work/names"
    while IFS= read -r name <&3; do
        padded "$copy/$name" >"$work/edited"
        changed_file "$copy/$name" "$work/edited" "$name" 'changed measured' image_record capture "$copy"
    done 3<"$work/names"
    rm "$copy/main.rs"
    ln -s "$(cd "$source" && pwd -P)/main.rs" "$copy/main.rs"
    reject 'missing measured file' image_record capture "$copy"
    echo 'indirect source' >>"$work/tested"
    cp -R "$out" "$tree"
    compare_proofs "$out" "$tree" >/dev/null
    reader CAPTURE_ROWS capture_rows
    ask "$CAPTURE_ROWS" reader "$dir/sources" "$series/capture.json" "$tree/CaptureDriver.log" >"$work/edits"
    reader_edits "$tree" 22 'capture report: invalid proof extension' 'driver proof mutations' \
        inspect_copy capture "$previous" "$tree" "$dir"
    changed_file "$tree/CaptureReceipt.olean" "$work/empty" object 'changed data' \
        recheck capture "$previous" "$tree" "$dir"
    changed_file "$tree/CaptureDriver.log" "$work/empty" rebuild 'different proof rebuild' \
        compare_proofs "$out" "$tree"
    : >"$tree/extra.log"
    reject 'driver proof inventory' renewed_extension capture "$previous" "$tree" "$prior"
    echo 'unexpected file' >>"$work/tested"
    measured capture "$source" "$archive/probe.json" labels >"$work/probes"
    "$check" labels "$work/images" "$work/tested" >"$work/readers"
    value "$dir/machine" /rejected_bits >"$work/bits"
    {
        printf '{"reader_changes":'; cat "$work/readers"
        printf ',"rejected_bits":'; cat "$work/bits"
        printf ',"probe_changes":'; cat "$work/probes"; printf '}'
    } >"$work/controls"
}
seed_controls() {
    local previous=$archive/capture out=$archive/proof prior=$work/prior dir=$work/seed tree=$work/proof
    value "$pins" /capture/combined >"$work/combined"
    { printf '{"combined":'; cat "$work/combined"; printf '}'; } >"$prior"
    extension seed "$previous" "$out" "$prior" '' "$dir"
    : >"$work/tested"
    cp -R "$out" "$tree"
    inspect_copy seed "$previous" "$tree" "$dir" >"$work/baseline"
    compare "$tree/seed-report.json" "$work/baseline"
    reader SEED_WORDS seed_words
    ask "$SEED_WORDS" reader "$dir/sources" "$tree/SeedArithmetic.log" >"$work/edits"
    reader_edits "$tree" 20 'seed report: invalid proof extension' 'generator source mutation coverage' \
        inspect_copy seed "$previous" "$tree" "$dir"
    "$check" flip "$tree/SeedImage.olean" >"$work/edited"
    changed_file "$tree/SeedImage.olean" "$work/edited" 'object byte' 'changed data in seed-report.json' \
        recheck seed "$previous" "$tree" "$dir"
    padded "$tree/seed-report.json" >"$work/edited"
    changed_file "$tree/seed-report.json" "$work/edited" 'report bytes' 'changed data' \
        compare "$tree/seed-report.json" "$work/baseline"
    : >"$tree/extra.log"
    reject 'proof inventory' renewed_extension seed "$previous" "$tree" "$prior"
    rm "$tree/extra.log" "$tree/SeedImage.olean"
    reject 'proof inventory' renewed_extension seed "$previous" "$tree" "$prior"
    ln -s "$(cd "$out" && pwd -P)/SeedImage.olean" "$tree/SeedImage.olean"
    reject 'archive contains a symlink' renewed_extension seed "$previous" "$tree" "$prior"
    printf '%s\n' 'extra file' 'missing object' 'indirect object' >>"$work/tested"
    compare "$archive/probe.json" "$archive/probe.json"
    image_record seed "$previous/stack/$run" yes >"$work/images"
    measured seed "$previous/stack/$run" "$archive/probe.json" labels >"$work/probes"
    printf '[]' >"$work/none"
    "$check" labels "$work/none" "$work/tested" >"$work/readers"
    {
        printf '{"reader_changes":'; cat "$work/readers"
        printf ',"image_changes":'; cat "$work/images"
        printf ',"probe_changes":'; cat "$work/probes"; printf '}'
    } >"$work/controls"
}
boundary_controls() {
    local prior=$archive/projection kept=$archive/observed copy=$work/copy n total found count=0
    boundary_observation "$prior" "$kept" "$work/summary"
    mkdir "$copy"
    cp "$kept/project" "$kept/allocation.json" "$kept/observation.json" "$copy/"
    reader BOUNDARY_BINDINGS boundary_bindings
    ask "$BOUNDARY_BINDINGS" observations "$copy/allocation.json" >"$work/edits"
    total=$(size "$work/edits" .)
    refused() {
        reject "$1" boundary_observation "$prior" "$copy" "$work/summary"
        count=$((count+1))
    }
    for ((n=0;n<total;n++)); do
        value "$work/edits" "/$n" >"$work/changed"
        "$check" pretty "$work/changed" >"$copy/allocation.json"
        refused 'changed allocation report'
    done
    padded "$kept/allocation.json" >"$copy/allocation.json"
    refused 'changed allocation report'
    cp "$kept/allocation.json" "$copy/allocation.json"
    "$check" shorten "$kept/observation.json" >"$copy/observation.json"
    refused 'different projection observation'
    cp "$kept/observation.json" "$copy/observation.json"
    : >"$copy/unexpected"
    refused 'observation files'
    rm "$copy/unexpected" "$copy/allocation.json"
    ln -s observation.json "$copy/allocation.json"
    refused symlink
    image_record boundary "$kept/project" yes >"$work/bindings"
    found=$(value "$work/bindings" .)
    [[ $count == 10 && $found == 37 ]] || die 'incomplete negative controls'
    printf '{"observations":%s,"bindings":37}' "$count" >"$work/controls"
}
refill_controls() {
    local boundary=$archive/boundary raw=$archive/replay.json count
    image_record refill "$boundary/observed/project" >"$work/machine"
    cp "$raw" "$work/replay.json"
    cp "$raw" "$work/fresh.json"
    trial() { refill_observation "$boundary" "$work/machine" "$work/replay.json" "$work/fresh.json"; }
    trial >/dev/null
    count=$(interpreter cross-controls "$raw" "$boundary/projection/seeded/probe.json" \
        "$boundary/observed/observation.json")
    padded "$raw" >"$work/fresh.json"
    reject 'different fresh generator replay' trial
    cp "$raw" "$work/fresh.json"
    padded "$raw" >"$work/replay.json"
    reject 'noncanonical refill observation' trial
    cp "$raw" "$work/replay.json"
    trial >/dev/null
    [[ $((count+2)) == 13 ]] || die 'incomplete refill controls'
    printf '{"cross_checks":13}' >"$work/controls"
}
push_controls() {
    local image=$archive/refill/boundary/observed/project report=$archive/push.json n total reason
    local prior=$archive/refill/replay.json compared visited
    image_record refill "$image" >"$work/generator"
    reader MAKOTO_IMAGE_READER image
    ask "$MAKOTO_IMAGE_READER" code "$image" "$here/projection_inputs/push.json" >"$work/code"
    reader PROJECTION_INPUTS projection_inputs
    ask "$PROJECTION_INPUTS" push "$work/code" >"$work/helper"
    "$check" overlay "$work/generator" "$work/helper" >"$work/machine"
    image_record push "$image" >"$work/decoded"
    for n in start words; do
        value "$work/machine" "/$n" >"$work/first"
        value "$work/decoded" "/$n" >"$work/second"
        same "$work/first" "$work/second" 'different push program'
    done
    packed "$work/machine" push
    interpreter push-summary "$report" >/dev/null
    interpreter summary "$prior" >/dev/null
    interpreter push-images "$work/machine" >"$work/edits"
    total=$(size "$work/edits" .)
    for ((n=0;n<total;n++)); do
        reason=$("$check" text "$work/edits" "/$n/0")
        value "$work/edits" "/$n/1" >"$work/changed"
        reject "$reason" packed "$work/changed" push
    done
    value "$work/decoded" /paths >"$work/paths"
    compared=$(interpreter push-compare-controls "$report" "$prior")
    visited=$(interpreter push-visits "$report" "$work/paths")
    [[ $compared == 55 && $total == 5 && $visited == 286 ]] || die 'incomplete push controls'
    printf '{"comparisons":55,"visits":286,"inputs":5}' >"$work/controls"
}
bridge_controls() {
    observer bridge "$archive/push/refill/boundary/projection/seeded/capture/stack/$run" \
        --report "$archive/bridge.json" --audit >"$work/controls"
}

if (( controls )); then
    "${stage}_controls"
    "$check" line "$work/controls"
else
    replay_series
fi
finished=yes
