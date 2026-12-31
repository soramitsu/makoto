#!/bin/sh
# Project the pinned memory routines and their edited copies. The reader
# of memory_calls.sh or memory_controls.sh leaves its options and plans in
# DIR, and the results go to the same directory.
set -eu
# bash clears set -e in command substitutions unless it runs in POSIX mode.
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
invalid() { echo "$1" >&2; exit 1; }
[ "$#" = 2 ] || invalid 'expected observation mode and directory'
mode=$1
case $mode in
    --memory-projection|--guard-inputs|--guard-observations) ;;
    *) invalid 'unknown memory observation' ;;
esac
dir=$(CDPATH='' cd -- "$2" && pwd)
work=$(mktemp -d)
# sh can end with status 0 at an unset variable. Every complete route
# sets the marker.
finished=
trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
tool() {
    dest=$work/$1
    mkdir "$dest"
    cp -R "$here/$1/src" "$here/$1/Kamotsu.toml" "$dest/"
    "${KAMOTSU:-kamotsu}" --package "$dest" build >&2
    echo "$dest/target/debug/$1"
}
join=${BODY_OBSERVATIONS:-$(tool body_observations)}
execute=${BODY_EXECUTION:-$(tool body_execution)}

# Run a reader. Its refusal can be silent, and an answer without a byte is a
# failure as well.
ask() {
    if ! "$@" >"$work/reply" 2>"$work/error" || ! test -s "$work/reply"; then
        if test -s "$work/error"; then cat "$work/error" >&2
        else echo "invalid input of $(basename "$1") $2" >&2
        fi
        exit 1
    fi
    cat "$work/reply"
}
names=$here/decode_programs
# The tags are places in these two lists.
ask "$join" lists "$names/targets.json" "$names/enums.json" >/dev/null
execution() { sh "$here/body_execution/run.sh" "$execute" "$1" "$2"; }
item() { ask "$join" memory-part "$1" "$2"; }
# Never replace a result.
emit() {
    set -C
    cat "$2" >"$dir/$1"
    set +C
}
regular() { [ -f "$1" ] && [ ! -L "$1" ] || invalid "$2"; }

# The pairs, the rows of the archive and the model with its functions.
inputs() {
    archive=$1/arm64/observations.json sail=$2 snapshot=$3 base=$(dirname "$2")/v8_base.sail
    regular "$archive" 'missing observations'
    regular "$sail" 'bad Sail file'
    regular "$base" 'missing base helpers'
    SAIL_SNAPSHOT=${SAIL_SNAPSHOT:-$(tool sail_snapshot)}
    hidden=${HIDDEN_SOURCES:-$(tool hidden_sources)}
    "$SAIL_SNAPSHOT" snapshot "$snapshot" "$work" >/dev/null
    gzip -dc "$work/armv9.c.gz" >"$work/model"
    "$SAIL_SNAPSHOT" model "$work/model" "$work" >/dev/null
    rm "$work/model" "$work/armv9.c.gz"
    ask "$hidden" index "$work/armv9.c" >"$work/spans"
    ask "$join" memory-inputs "$archive" "$here/decode_programs/targets.json" "$sail" \
        "$work/armv9.c" "$work/spans" >"$work/inputs"
    ask "$join" memory-base "$base" "$work/armv9.c" "$work/spans" >"$work/base"
    # The unedited helpers must have the alignment profile of the retail run.
    retail
    ask "$join" memory-profile "$work/base" "$work/retail" >"$work/request"
    execution profiles "$work/request" >"$work/answers"
    ask "$join" memory-profiled "$work/answers" >/dev/null
    # The offset and alignment helpers have their own pins.
    folder=$(dirname "$sail")
    ask "$helpers" sources "$folder/v8_base.sail" "$folder/builtins.sail" "$folder/prelude.sail" >"$work/found"
    ask "$join" memory-groups "$work/found" "$work/armv9.c" "$work/spans" >"$work/groups"
}
# The controls that the packet program writes for the whole retail run.
retail() {
    packets=${SAIL_PACKETS:-$(tool sail_packets)}
    ask "$packets" profile 20069980 >"$work/packet"
    ask "$packets" controls "$work/packet" >"$work/retail"
}
# Compare every request on both sides.
bodies() {
    ask "$join" memory-projections "$work/inputs" >"$work/request"
    execution projections "$work/request" >"$work/answers"
    ask "$join" memory-bodies "$work/inputs" "$work/answers" >"$work/bodies"
}
# One group of address or alignment helpers.
group() {
    execution definitions "$1" >"$work/trees" || return $?
    "$helpers" "$2" "$work/trees" || return $?
}
# The refusal of an edited group as a JSON string, or an empty one. Both
# readers refuse with status 1 and a reason, which memory_challenges
# compares with the expected one. Any other failure stops the driver.
reason() {
    : >"$work/accepted"
    : >"$work/refusal"
    : >"$work/trees"
    status=0
    group "$@" >"$work/accepted" 2>"$work/refusal" || status=$?
    if [ "$status" = 0 ]; then
        printf '""'
    elif [ "$status" = 1 ] && [ -s "$work/refusal" ]; then
        ask "$join" explained "$work/refusal"
    else
        cat "$work/refusal" >&2
        echo "failed run of the $2 reader (status $status)" >&2
        exit 1
    fi
}
# Run the edits of the plan and let memory_challenges check the results.
controls() {
    challenges=${MEMORY_CHALLENGES:-$(tool memory_challenges)}
    item "$work/inputs" 0 >"$work/pairs"
    ask "$join" memory-union "$work/pairs" "$work/terms" >"$work/all"
    ask "$join" memory-requests "$work/inputs" >"$work/requests"
    ask "$challenges" plan "$work/requests" "$work/all" >"$work/plan"
    ask "$join" memory-schedule "$work/inputs" "$work/base" "$work/plan" >"$work/schedule"
    item "$work/schedule" 0 >"$work/request"
    execution projections "$work/request" >"$work/projected"
    item "$work/schedule" 1 >"$work/request"
    execution partitions "$work/request" >"$work/parted"
    item "$work/plan" 3 >"$work/changes"
    n=$(jq length "$work/changes") i=0
    {
        printf '['
        while [ "$i" -lt "$n" ]; do
            [ "$i" = 0 ] || printf ','
            ask "$join" memory-edit "$work/groups" "$work/plan" "$i" >"$work/edited"
            reason "$work/edited" "$(jq -r --argjson i "$i" '.[$i][0]' "$work/changes")"
            i=$((i+1))
        done
        printf ']'
    } >"$work/reasons"
    ask "$join" memory-outcomes "$work/plan" "$work/projected" "$work/parted" "$work/reasons" >"$work/observed"
    ask "$challenges" check "$work/requests" "$work/observed" >"$work/controls"
}

case $mode in
    --memory-projection)
        archive=$(jq -r .archive "$dir/options")
        sail=$(jq -r .sail "$dir/options")
        snapshot=$(jq -r .snapshot "$dir/options")
        helpers=${MEMORY_HELPERS:-$(tool memory_helpers)}
        inputs "$archive" "$sail" "$snapshot"
        for i in 0 1; do ask "$join" memory-trees "$work/groups" "$i" >"$work/group$i"; done
        ask group "$work/group0" offsets >"$work/offsets"
        ask group "$work/group1" alignment >"$work/aligned"
        case $(cat "$work/aligned") in
            *[!0-9]*) echo 'invalid alignment cases' >&2; exit 1 ;;
        esac
        echo "Projected 128 UXTX cases and $(cat "$work/aligned") alignment cases."
        bodies
        echo "Projected $(jq -r '.[3]' "$work/bodies") memory requests and $(jq -r '.[4]' "$work/bodies") paths on each side."
        item "$work/base" 0 >"$work/helpers"
        ask "$join" memory-cases "$work/base" >"$work/request"
        execution partitions "$work/request" >"$work/answers"
        ask "$join" memory-partitions "$work/answers" >"$work/parts"
        echo "Projected $(jq -r '.[2]' "$work/parts") symbolic helper cases through MemSingle."
        item "$work/groups" 0 >"$work/first"
        item "$work/groups" 1 >"$work/second"
        ask "$join" memory-union "$work/first" "$work/second" >"$work/both"
        ask "$join" memory-union "$work/helpers" "$work/both" >"$work/terms"
        controls
        echo "Rejected $(jq '.[2] | length' "$work/controls") one-sided edits. Generated $(
            jq '.[1] | length' "$work/controls") coordinated changed-input challenges for Lean."
        version=$("${Z3:-z3}" --version | awk '{print $3}')
        case $version in
            [0-9]*.[0-9]*) ;;
            *) echo 'invalid Z3 version' >&2; exit 1 ;;
        esac
        ask "$join" memory-modules "$work/bodies" "$work/parts" "$work/offsets" "$work/controls" >"$work/modules"
        ask "$join" memory-report "$work/inputs" "$work/groups" "$work/bodies" "$work/parts" \
            "$work/aligned" "$work/controls" "$version" >"$work/report"
        emit modules "$work/modules"
        emit terms "$work/terms"
        emit observations "$work/report"
        ;;
    --guard-inputs)
        archive=$(jq -r '.[0]' "$dir/options")
        sail=$(jq -r '.[1]' "$dir/options")
        snapshot=$(jq -r '.[2]' "$dir/options")
        helpers=${MEMORY_HELPERS:-$(tool memory_helpers)}
        inputs "$archive" "$sail" "$snapshot"
        bodies
        item "$work/inputs" 0 >"$work/pairs"
        item "$work/base" 0 >"$work/helpers"
        item "$work/base" 1 >"$work/profile"
        ask "$join" memory-union "$work/pairs" "$work/helpers" >"$work/both"
        ask "$join" memory-union "$work/both" "$work/profile" >"$work/sources"
        ask "$join" memory-requests "$work/inputs" >"$work/rows"
        ask "$join" memory-member "$work/rows" 20 >"$work/requests"
        emit sources "$work/sources"
        emit rows "$work/rows"
        emit requests "$work/requests"
        ;;
    --guard-observations)
        retail
        ask "$join" memory-guards "$dir/sources" "$dir/rows" "$dir/plan" "$dir/cases" "$work/retail" >"$work/schedule"
        item "$work/schedule" 0 >"$work/request"
        execution projections "$work/request" >"$work/projected"
        item "$work/schedule" 1 >"$work/request"
        execution partitions "$work/request" >"$work/parted"
        item "$work/schedule" 2 >"$work/request"
        execution profiles "$work/request" >"$work/profiled"
        ask "$join" memory-guarded "$dir/cases" "$work/projected" "$work/parted" "$work/profiled" >"$work/results"
        item "$work/results" 0 >"$work/diagnostics"
        item "$work/results" 1 >"$work/partitions"
        emit diagnostics "$work/diagnostics"
        emit partitions "$work/partitions"
        ;;
esac
finished=yes
