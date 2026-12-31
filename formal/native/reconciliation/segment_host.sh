# The 33 segments of the retail call for scripts that replay them. Source
# this file after setting
#   here   this folder
#   work   a private folder
#   sdk    the Unicorn folder with include and lib
# A function returns 3 after a refusal of the evidence, with the reason on
# standard error. A failed copy, a missing program or a signal is an error of
# the run and gives another status, so a control cannot take it for a
# refusal. DIR is the folder of a proposed call and holds
#   images  the digests of both timed links
#   plan    the predicted schedule
#   trial   image, columns, prefixes, states and accesses of the emulator
#   parts   the position and length of each segment in pcs
#   pcs     the predicted instruction offsets
ask_dir=$work
. "$here/ask_checker.sh"
segment_self_hosted() {
    sh "$here/../toolchain.sh" --ordinary "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" \
        "$here/$1" "$work/tools/$1" >&2 || return 1
    echo "$work/tools/$1"
}
# The self-hosted driver cannot read every package yet, and its runtime
# needs too much memory for the columns and traces.
segment_compiled() {
    src=$here/$1
    if [ "$1" = image ]; then src=$here/../image; fi
    mkdir "$work/tools/$1.build"
    cp -R "$src/src" "$src/Kamotsu.toml" "$work/tools/$1.build/" || return 1
    "${KAMOTSU:-kamotsu}" --package "$work/tools/$1.build" build >&2 || return 1
    echo "$work/tools/$1.build/target/debug/$1"
}
segment_digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}
segment_refuse() { echo "$1" >&2; return 3; }
# segment_status STATUS CHECKER ; a checker refuses with status 1. Under set -e
# the sh of macOS gives the same status when the program is missing.
segment_status() {
    case $1 in
        0) ;;
        1) command -v "$2" >/dev/null 2>&1 || return 1
           return 3 ;;
        *) return 1 ;;
    esac
}
# segment_ask CHECKER ARGS... ; print the answer or give one of these.
segment_ask() {
    segment_code=0
    ask_checker "$@" || segment_code=$?
    if [ "$ask_verdict" = failed ]; then return 1; fi
    segment_status "$segment_code" "$1"
}

# The readers of the replay itself.
segment_tools() {
    [ -d "$work/tools" ] || mkdir "$work/tools"
    PATH_CONTROLS=${PATH_CONTROLS:-$(segment_self_hosted path_controls)} || return 1
    SEGMENT_FILES=${SEGMENT_FILES:-$(segment_self_hosted segment_files)} || return 1
    SEGMENT_TRIAL=${SEGMENT_TRIAL:-$(segment_compiled segment_trial)} || return 1
    SEGMENT_REPLAY=${SEGMENT_REPLAY:-$(segment_compiled segment_replay)} || return 1
    MEMORY_FOOTPRINT=${MEMORY_FOOTPRINT:-$(segment_compiled memory_footprint)} || return 1
    SAIL_PACKETS=${SAIL_PACKETS:-$(segment_compiled sail_packets)} || return 1
    export PATH_CONTROLS SEGMENT_TRIAL
}

# segment_propose EVIDENCE DIR ; predict the trace and run the call once.
segment_propose() {
    [ "$(printf '\1\0' | od -An -tu2 | tr -d ' ')" = 1 ] || { segment_refuse 'little-endian host required'; return 1; }
    VECTOR_TRIALS=${VECTOR_TRIALS:-$(segment_self_hosted vector_trials)} || return 1
    SAIL_TRIALS=${SAIL_TRIALS:-$(segment_self_hosted sail_trials)} || return 1
    MACHO_IMAGE=${MACHO_IMAGE:-$(segment_compiled image)} || return 1
    TIMED_CLOSURE=${TIMED_CLOSURE:-$(segment_compiled timed_closure)} || return 1
    VECTOR_CHECKS=${VECTOR_CHECKS:-$(segment_compiled vector_checks)} || return 1
    RETAIL_LINK=${RETAIL_LINK:-$(segment_compiled retail_link)} || return 1
    RETAIL_SCHEDULE=${RETAIL_SCHEDULE:-$(segment_compiled retail_schedule)} || return 1
    export VECTOR_TRIALS SAIL_TRIALS MACHO_IMAGE TIMED_CLOSURE VECTOR_CHECKS RETAIL_LINK
    mkdir "$2" || return 1
    sh "$here/grouped_links.sh" "$1" chain "$2/links" >"$2/images" || return 1
    sh "$here/segment_trial/run.sh" --sdk "$sdk" --image "$2/links/0/image" --output "$2/trial" || return 1
    ask_checker "$RETAIL_SCHEDULE" raw-input "$2/trial/image" "$2/trial/columns" >"$2/raw" || return 1
    # One line of JSON comes before the offsets.
    head -n 1 "$2/raw" >"$2/plan" || return 1
    at=$(($(wc -c <"$2/plan")))
    segment_slice "$2/raw" "$at" "$(($(wc -c <"$2/raw")-at))" >"$2/pcs" || return 1
    rm "$2/raw"
    # The digest of the pinned link, not of the copy that was scheduled.
    pin=$(sed 's/^\["\([0-9a-f]*\)".*/\1/' "$2/images") || return 1
    ask_checker "$SEGMENT_TRIAL" schedule "$2/plan" "$pin" "$2/trial/prefixes" "$(($(wc -c <"$2/pcs")))" >"$2/parts"
}

# segment_slice FILE POSITION LENGTH
segment_slice() { ask_checker "$SEGMENT_TRIAL" slice "$1" "$2" "$3"; }

# segment_objects INDEX DIR OUT ; the bytes of all objects of one segment.
segment_objects() {
    ask_checker "$SEGMENT_TRIAL" objects "$1" "$2/trial/states" "$2/trial/image" >"$3" || return 1
    "$SEGMENT_TRIAL" parts "$1" >"$3.parts" || return 1
    # The even segments are pieces of the caller and read no column.
    [ -s "$3.parts" ] || [ "$(($1%2))" = 0 ] || { echo 'invalid Core inputs' >&2; return 1; }
    while read -r at length; do
        segment_slice "$2/trial/columns" "$at" "$length" >>"$3" || return 1
    done <"$3.parts"
}

# segment_request INDEX DIR OUT ; the bytes that one model process receives.
segment_request() {
    ask_checker "$SEGMENT_TRIAL" bank "$1" "$2/trial/states" >"$3.bank" || return 1
    ask_checker "$SEGMENT_TRIAL" spans "$1" "$(($(wc -c <"$2/trial/image")))" >"$3.spans" || return 1
    segment_objects "$1" "$2" "$3.data" || return 1
    ask_checker "$SEGMENT_REPLAY" request "$1" "$3.bank" "$3.spans" "$3.data" >"$3"
}

# segment_read INDEX ARCHIVE NEW-DIR ; copy one recorded reply.
segment_read() {
    mkdir "$3" || return 1
    for file in out:4000000 pc.bin:8000000 memory.bin:4000000; do
        segment_code=0
        "$PATH_CONTROLS" file "$2/$1/${file%:*}" "${file#*:}" >"$3/${file%:*}" 2>/dev/null || segment_code=$?
        # An empty file gives no output. The readers of the reply refuse it.
        segment_status "$segment_code" "$PATH_CONTROLS" || segment_code=$?
        case $segment_code in
            0) ;;
            3) segment_refuse "invalid segment $1 ${file%:*}"; return ;;
            *) echo 'the file reader failed' >&2; return 1 ;;
        esac
    done
}

# segment_validate INDEX DIR REPLY OUT ; check one reply and write its record.
segment_validate() {
    states=$2/trial/states now=$work/validate
    rm -rf "$now"
    mkdir "$now" || return 1
    segment_request "$1" "$2" "$now/request" || return 1
    { ask_checker "$SEGMENT_TRIAL" lengths "$1" "$(($(wc -c <"$2/trial/image")))" >"$now/initial" &&
        cat "$now/request.data" >>"$now/initial"; } || return 1
    segment_ask "$MEMORY_FOOTPRINT" response "$3/out" "$now/initial" >"$now/fields" || return
    segment_ask "$SEGMENT_TRIAL" actual "$1" "$states" "$now/fields" >"$now/actual" || return
    ask_checker "$SEGMENT_TRIAL" state "$1" "$states" >"$now/expected" || return 1
    ask_checker "$SEGMENT_TRIAL" step "$1" "$2/plan" >"$now/step" || return 1
    line=$(sed -n "$(($1+1))p" "$2/parts") || return 1
    segment_slice "$2/pcs" "${line% *}" "${line#* }" >"$now/predicted" || return 1
    segment_ask "$SEGMENT_REPLAY" boundary "$1" "$now/step" "$now/actual" "$now/expected" "$3/pc.bin" "$now/predicted" \
        >"$now/said" || return
    segment_ask "$SEGMENT_TRIAL" post "$1" "$states" "$now/actual" "$2/trial/prefixes" >"$now/said" || return
    if [ $(($1%2)) = 0 ] && [ "$1" -lt 32 ]; then
        # The state equals the proposed one. Its registers and descriptors
        # still have to be those of a batch entry.
        segment_ask "$SEGMENT_TRIAL" entry "$1" "$states" "$2/trial/prefixes" >"$now/entry" || return
        segment_ask "$RETAIL_LINK" incoming "$now/entry" >"$now/said" || return
    fi
    ask_checker "$SEGMENT_TRIAL" accesses "$1" "$2/trial/accesses" >"$now/observed" || return 1
    head -c 1000000 "$2/trial/columns" >"$now/kinds" || return 1
    segment_ask "$MEMORY_FOOTPRINT" contract "$now/observed" "$now/kinds" >"$now/said" || return
    segment_ask "$MEMORY_FOOTPRINT" compare "$now/observed" "$2/trial/image" "$3/pc.bin" "$3/memory.bin" >"$now/memory" || return
    ask_checker "$SEGMENT_TRIAL" record "$1" "$states" "$now/actual" "$now/step" "$now/request" "$3/out" "$now/memory" >"$4"
}

# segment_verify DIR ARCHIVE OUT ; check every reply, then the whole trace.
segment_verify() {
    rm -rf "$work/replies"
    mkdir "$work/replies" || return 1
    : >"$work/records"
    : >"$work/reached"
    i=0
    while [ "$i" -lt 33 ]; do
        segment_read "$i" "$2" "$work/replies/$i" || return
        segment_validate "$i" "$1" "$work/replies/$i" "$work/record" || return
        cat "$work/record" >>"$work/records" || return 1
        cat "$work/replies/$i/pc.bin" >>"$work/reached" || return 1
        rm -r "$work/replies/$i" || return 1
        i=$((i+1))
    done
    ask_checker "$SEGMENT_TRIAL" document "$1/plan" "$1/images" "$1/trial/prefixes" "$1/trial/states" "$work/records" \
        >"$work/observed" || return 1
    segment_ask "$SEGMENT_REPLAY" join "$work/observed" "$work/reached" >"$3"
}

# segment_boot DIR OUT ; the layout and the memory of the uninterrupted run.
segment_boot() {
    ask_checker "$SEGMENT_TRIAL" boot "$(($(wc -c <"$1/trial/image")))" >"$2.layout" || return 1
    ask_checker "$SEGMENT_TRIAL" setup "$1/trial/image" >"$2.setup" || return 1
    tail -c "$(($(wc -c <"$1/trial/image")+200))" "$2.setup" >"$2.memory" || return 1
    rm "$2.setup" || return 1
    cat "$1/trial/columns" >>"$2.memory" || return 1
    ask_checker "$SAIL_PACKETS" boot-data "$2.layout" "$2.memory" >"$2.pair" || return 1
    # The command and the expected opening have different headers and
    # share everything after them.
    [ "$(wc -c <"$2.pair")" -ge 6016 ] || { segment_refuse 'wrong boot image'; return; }
    { segment_slice "$2.pair" 0 1024 && segment_slice "$2.pair" 1824 "$(($(wc -c <"$2.pair")-1824))"; } >"$2" || return 1
    rm "$2.pair"
}

# segment_continuous DIR ARCHIVE EDIT OUT ; check one uninterrupted run.
# EDIT 1 to 6 changes one byte of the recording that is read.
segment_continuous() {
    [ -s "$work/boot" ] || segment_boot "$1" "$work/boot" || return
    ask_checker "$SEGMENT_FILES" stops "$1/plan" >"$work/stops" || return 1
    segment_ask "$SAIL_PACKETS" replay "$work/boot.layout" "$work/boot.memory" "$work/stops" "$2" "$3" >"$work/metadata" || return
    segment_verify "$1" "$2" "$work/joined" || return
    segment_ask "$SAIL_PACKETS" attach "$work/joined" "$work/metadata" >"$4"
}
