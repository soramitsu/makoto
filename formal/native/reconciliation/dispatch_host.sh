# Shell operations shared by the dispatch and terminal drivers. Source this
# file after proof_host.sh and call proof_start first. The Makoto readers
# own every parsed source, comparison and report byte. These functions
# authenticate the inputs, pass them on in their recorded order and start
# Clang. The digests are in dispatch_pins.json.

# dispatch_start creates the private folder of proof_start. A run counts as
# success only after dispatch_done: macOS /bin/sh ends with status 0 after an
# unset variable when an EXIT trap is set.
dispatch_start() {
    proof_start
    finished=
    trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
}
dispatch_done() { dispatch_sound; finished=yes; }

# dispatch_sha FILE prints a digest. It usually runs inside an argument,
# where the shell ignores its status. A failure therefore leaves a mark that
# dispatch_sound refuses before a driver publishes its files or succeeds.
dispatch_sha() { proof_archive digest "$1" || { : >"$work/unread"; exit 1; }; }
dispatch_sound() { [ ! -e "$work/unread" ] || proof_die 'missing digest'; }

dispatch_pin() { proof_value "$here/dispatch_pins.json" "/$1"; }

# dispatch_read OUTPUT FILE LIMIT [SHA256] copies one regular file.
dispatch_read() {
    dispatch_out=$1
    shift
    proof_archive read "$@" >"$dispatch_out" || exit 1
}

dispatch_folder() { CDPATH='' cd -- "$1" && pwd -P; }

# dispatch_json FILTER FILE... prints compact JSON.
dispatch_json() {
    dispatch_filter=$1
    shift
    jq -c "$dispatch_filter" "$@" || exit 1
}

# dispatch_same LEFT RIGHT REASON compares two JSON values.
dispatch_same() {
    proof_archive compact "$1" >"$work/tmp/left" || exit 1
    proof_archive compact "$2" >"$work/tmp/right" || exit 1
    cmp -s "$work/tmp/left" "$work/tmp/right" || proof_die "$3"
}

# dispatch_split FILE OUTPUT... separates fields that end with a zero byte.
# The last field ends with the file. Any other number of fields is refused.
dispatch_split() {
    dispatch_rest=$1
    shift
    while [ "$#" -gt 1 ]; do
        proof_reader step_control
        "$reader" split "$dispatch_rest" "$1" "$work/tmp/rest.$#" || exit 1
        [ "$dispatch_rest" = "$work/tmp/rest.$(($# + 1))" ] && rm "$dispatch_rest"
        dispatch_rest=$work/tmp/rest.$#
        shift
    done
    [ -z "$(tr -dc '\000' <"$dispatch_rest" | tr '\000' x)" ] || proof_die 'invalid Core inputs'
    mv "$dispatch_rest" "$1"
}

# dispatch_arm PACKET checks the Arm sources and copies them to $work/arm.
# names.json lists them in the order of the readers.
dispatch_arm() {
    [ ! -d "$work/arm" ] || return 0
    proof_call "$work/arm.json" arm_sources inspect new "$1/inputs/new/arm-v9.4-a"
    jq -c '[.inputs[][0]]' "$work/arm.json" >"$work/names.json"
    jq -r '.inputs[] | .[1] + " " + .[0]' "$work/arm.json" >"$work/tmp/arm"
    mkdir "$work/arm"
    while read -r dispatch_sum dispatch_name; do
        mkdir -p "$work/arm/$(dirname "$dispatch_name")"
        dispatch_read "$work/arm/$dispatch_name" "$1/inputs/new/arm-v9.4-a/$dispatch_name" 12582912 "$dispatch_sum"
    done <"$work/tmp/arm"
}

# dispatch_text OUTPUT joins all Arm sources with line breaks.
dispatch_text() {
    dispatch_first=1
    cut -d' ' -f2- "$work/tmp/arm" >"$work/tmp/files"
    while read -r dispatch_name; do
        [ -n "$dispatch_first" ] || echo
        dispatch_first=
        cat "$work/arm/$dispatch_name"
    done <"$work/tmp/files" >"$1"
}

# The four instruction files, for the operand and execution readers.
dispatch_instructions='src/instrs32.sail src/instrs64.sail src/instrs64_sve.sail src/instrs64_sme.sail'

# dispatch_source reads the Sail decoders: [tables, misses, routes].
dispatch_source() {
    [ ! -e "$work/source.json" ] || return 0
    set --
    while read -r dispatch_name; do set -- "$@" "$work/arm/$dispatch_name"; done <<END
$(jq -r '.[]' "$work/names.json")
END
    proof_call "$work/source.json" dispatch_clauses read "$work/names.json" "$@"
}

# dispatch_generated MODEL DIRECTORY reads the generated decoders, checks
# their scratch regions and writes
#   model.json    [tables, misses, routes, number of checked tags]
#   checked.json  the checked tags
#   groups        the names in order, and regions/NAME for each
dispatch_generated() {
    mkdir -p "$2/regions"
    proof_call "$2/native.json" dispatch_decode model "$1"
    jq -c '[to_entries[] | ["z__Decode" + .key, .value[1], .value[0][3]]]' "$2/native.json" >"$2/request.json"
    proof_call "$2/spans.json" helper_bindings regions "$2/request.json" "$1"
    jq -c '[.[][2]]' "$2/native.json" >"$2/bounds.json"
    dispatch_same "$2/spans.json" "$2/bounds.json" 'different scratch region'
    jq -c 'def part(f): map(select(f)); to_entries | [
        (part(.value[0][1] != null) | map({key, value: .value[0][0]}) | from_entries),
        (part(.value[0][1] != null) | map({key, value: .value[0][1]}) | from_entries),
        (part(.value[0][1] == null) | map({key, value: .value[0][0]}) | from_entries),
        (part(.value[0][1] != null) | map(.value[0][2][]) | unique | length)]' "$2/native.json" >"$2/model.json"
    jq -c '[.[] | select(.[0][1] != null) | .[0][2][]] | unique' "$2/native.json" >"$2/checked.json"
    jq -r 'to_entries[] | "\(.key) \(.value[2][0]) \(.value[2][1])"' "$2/native.json" >"$2/groups"
    while read -r dispatch_name dispatch_start dispatch_stop; do
        tail -c "+$((dispatch_start + 1))" "$1" | head -c "$((dispatch_stop - dispatch_start))" \
            >"$2/regions/$dispatch_name"
    done <"$2/groups"
}

# dispatch_library PACKET DIRECTORY unpacks the Sail runtime. The listing of
# its files goes to $work/library.json.
dispatch_library() {
    proof_reader sail_library
    SAIL_LIBRARY=$reader sh "$here/sail_library/stage.sh" "$1/inputs/releases/sail-0.19.tbz" "$2" \
        >"$work/library.json" || exit 1
}

# dispatch_verified SOURCES LOGS prints the number of audited results.
# SOURCES and LOGS are JSON objects from module names to text.
dispatch_verified() {
    proof_call "$work/tmp/verified" dispatch_links verified "$1" "$2"
    cat "$work/tmp/verified"
}

# dispatch_logs DIRECTORY prints the compiler output that proof_replay kept
# as one JSON object in the order of its build plan.
dispatch_logs() {
    while read -r dispatch_level dispatch_name; do
        jq -Rs --arg name "$dispatch_name" '{($name): .}' "$1/logs/$dispatch_name.log" || : >"$work/unread"
    done <"$work/tmp/plan" | jq -cs add
    dispatch_sound
}

# dispatch_shown FILTER FILE prints a value as the reports of the drivers
# show it: names and text in single quotes, a space after each separator.
dispatch_shown() {
    jq -r "def shown: if type == \"object\" then \"{\" + ([to_entries[] | \"'\" + .key + \"': \" + (.value | shown)] |
            join(\", \")) + \"}\"
        elif type == \"array\" then \"[\" + (map(shown) | join(\", \")) + \"]\"
        elif type == \"string\" then \"'\" + . + \"'\"
        elif . == true then \"True\" elif . == false then \"False\" elif . == null then \"None\"
        else tostring end; $1 | shown" "$2"
}

# dispatch_pretty VALUE.json OUTPUT writes a report.
dispatch_pretty() { proof_archive pretty "$1" >"$2" || exit 1; }

# dispatch_quote TEXT prints a JSON string.
dispatch_quote() { jq -cn --arg text "$1" '$text'; }

# dispatch_modules OBJECT DIRECTORY writes each member as NAME.lean.
dispatch_modules() {
    jq -r 'keys_unsorted[]' "$1" >"$work/tmp/members"
    while read -r dispatch_name; do
        case $dispatch_name in ''|*[!A-Za-z0-9_]*) proof_die 'invalid module name' ;; esac
        [ ! -e "$2/$dispatch_name.lean" ] || proof_die "duplicate module $dispatch_name"
        jq -j --arg name "$dispatch_name" '.[$name]' "$1" >"$2/$dispatch_name.lean"
    done <"$work/tmp/members"
}

# dispatch_digests DIRECTORY prints the digest of each NAME.lean by name.
dispatch_digests() {
    for dispatch_name in "$1"/*.lean; do
        dispatch_file=${dispatch_name##*/}
        printf '%s %s\n' "${dispatch_file%.lean}" "$(dispatch_sha "$dispatch_name")"
    done | jq -Rcn '[inputs | split(" ") | {(.[0]): .[1]}] | add'
}

# dispatch_linked DISPATCH WRAPPERS PENDING SELECTION writes the modules of
# the linked proof to files.json and the identity of the inputs to
# identity.json.
dispatch_linked() {
    dispatch_read "$work/stock.json" "$1/report.json" 2097152 "$(dispatch_pin dispatch)"
    dispatch_read "$work/variant.json" "$2/report.json" 2097152 "$(dispatch_pin variant)"
    dispatch_read "$work/selected.json" "$4" 2097152
    dispatch_read "$work/pending.json" "$3/report.json" 1048576 "$(dispatch_pin pending)"
    proof_call "$work/linked.json" dispatch_links sources "$here" "$1" "$2" "$3" \
        "$work/stock.json" "$work/variant.json" "$work/selected.json" "$work/pending.json"
    dispatch_json '.[0]' "$work/linked.json" >"$work/files.json"
    dispatch_json '.[1]' "$work/linked.json" >"$work/identity.json"
}

# dispatch_bindings PACKET ARM SELECTION FORMALS authenticates the linked
# proof in base.json, writes its modules to files.json and those of the
# argument bindings to more.json, and their digests to digests.json.
dispatch_bindings() {
    dispatch_read "$work/base.json" "$2/compiler/linked/report.json" 2097152 "$(dispatch_pin linked)"
    dispatch_linked "$2/dispatch" "$2/compiler/variant" "$2/compiler/pending" "$3"
    dispatch_json .inputs "$work/base.json" >"$work/tmp/inputs"
    dispatch_same "$work/tmp/inputs" "$work/identity.json" 'different linked proof'
    dispatch_arm "$1"
    dispatch_source
    dispatch_json '.[0]' "$work/source.json" >"$work/tables.json"
    dispatch_read "$work/formals.json" "$4" 2097152 "$(dispatch_pin formals)"
    dispatch_read "$work/bindings.lean" "$here/DispatchBindings.lean" 1048576
    dispatch_read "$work/step.lean" "$here/BindingStep.lean" 1048576
    proof_call "$work/more.json" dispatch_links signatures "$work/tables.json" "$work/formals.json" \
        "$work/bindings.lean" "$work/step.lean"
    jq -en --slurpfile files "$work/files.json" --slurpfile more "$work/more.json" '
        ($more[0] | length) == 47 and all($more[0] | keys[]; . as $name | $files[0] | has($name) | not)' \
        >/dev/null || proof_die 'wrong additional modules'
    mkdir "$work/additional"
    dispatch_modules "$work/more.json" "$work/additional"
    dispatch_digests "$work/additional" >"$work/digests.json"
}

# dispatch_runtime DIRECTORY authenticates the runtime next to the sources
# that are compiled with it. It unpacks lib/ from the packet when absent.
dispatch_runtime() {
    [ ! -e "$1/sail.c" ] || return 0
    [ -d "$1/lib" ] || dispatch_library "$packet" "$1/lib"
    jq -r '.runtime | to_entries[] | .value + " " + .key' "$here/top_probes/abi.json" >"$work/tmp/runtime"
    while read -r dispatch_sum dispatch_name; do
        dispatch_read "$1/$dispatch_name" "$1/lib/$dispatch_name" 16777216 "$dispatch_sum"
    done <"$work/tmp/runtime"
}

# dispatch_machine DIRECTORY SOURCE PROGRAM OBJECT CLANG GMP [FLAG]
# Link the driver SOURCE.c in DIRECTORY with the runtime and with one
# compiled model.
dispatch_machine() {
    dispatch_dir=$1 dispatch_source_name=$2 dispatch_program=$3 dispatch_object=$4 dispatch_clang=$5 dispatch_gmp=$6
    shift 6
    dispatch_runtime "$dispatch_dir"
    (
        cd "$dispatch_dir"
        "$dispatch_clang" "$@" -O0 -DHAVE_SETCONFIG -I "$dispatch_gmp/include" "$dispatch_source_name.c" elf.c rts.c \
            sail.c sail_failure.c sail_config.c cJSON.c "$dispatch_object" -L "$dispatch_gmp/lib" -lgmp -lz \
            -o "$dispatch_program"
    ) || proof_die 'cannot link the reset machine'
}

# dispatch_signal STATUS prints the exit code as the reports record it. A
# signal is a negative number.
dispatch_signal() { if [ "$1" -gt 128 ]; then echo "-$(($1 - 128))"; else echo "$1"; fi; }
