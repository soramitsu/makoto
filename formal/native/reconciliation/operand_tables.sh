# Stages that project the authenticated Arm sources and the generated C
# model into tables. operand_proofs.sh sources this file.
#
# A stage composes the requests of the readers with json_rows templates.
# The readers compare Sail with C and produce the table bytes.
arm=$work/arm

rows() { output=$1; shift; proof_call "$output" json_rows "$@"; }

# lined OUTPUT ROWS TEMPLATE... writes one line for each row, or nothing.
lined() {
    if [ "$(proof_archive count "$2")" = 0 ]; then : >"$1"; return; fi
    output=$1
    shift
    proof_call "$output" json_rows lines "$@"
}

# holds REASON TEMPLATE [NAME FILE]... refuses unless the template is true.
holds() {
    reason=$1
    shift
    proof_reader json_rows
    call_status=0
    held=$("$reader" one "$@" 2>/dev/null) || call_status=$?
    [ "$call_status" -le 1 ] || proof_fail "json_rows ended with status $call_status"
    [ "$held" != true ] || return 0
    [ "$call_status" != 0 ] || [ -n "$held" ] || proof_fail 'json_rows gave no answer'
    proof_inputs json_rows "$@"
    proof_die "$reason"
}

# shown FORMAT FILE prints a value as the Python driver did. Assign it before
# it is printed, since echo does not see a failure.
shown() { proof_call "$tmp/shown.line" json_rows "$@"; cat "$tmp/shown.line"; }

# same_count A B REASON requires two arrays or objects of equal size. Two
# failed reads would also be equal strings, so each one is checked first.
same_count() {
    counted_first=$(proof_archive count "$1") || exit $?
    counted_second=$(proof_archive count "$2") || exit $?
    [ "$counted_first" = "$counted_second" ] || proof_die "$3"
}

# text FILE POINTER prints one decoded string.
text() { proof_archive text "$1" "$2"; }

# arm_inputs authenticates the Arm sources below $arm/src and joins them,
# in packet order, in $arm/text.
arm_inputs() {
    [ ! -e "$arm/text" ] || return 0
    tree=$(option packet)/inputs/new/arm-v9.4-a
    mkdir -p "$arm"
    proof_call "$arm/info.json" arm_sources inspect new "$tree"
    rows "$arm/pins.json" one '["$!each","$info/inputs",["$!join"," ","$"]]' info "$arm/info.json"
    proof_archive lines "$arm/pins.json" >"$arm/pins"
    : >"$arm/joined"
    while read -r name digest; do
        mkdir -p "$arm/${name%/*}"
        proof_archive read "$tree/$name" 12582912 "$digest" >"$arm/$name" || exit 1
        [ ! -s "$arm/joined" ] || echo >>"$arm/joined"
        cat "$arm/$name" >>"$arm/joined"
    done <"$arm/pins"
    mv "$arm/joined" "$arm/text"
}

# arm_bodies reads every declaration and decoder of the instruction files
# into $arm/declarations.json, callers.json and offsets.json.
arm_bodies() {
    [ ! -e "$arm/callers.json" ] || return 0
    arm_inputs
    set -- instrs32 instrs64 instrs64_sve instrs64_sme
    printf '["src/%s.sail","src/%s.sail","src/%s.sail","src/%s.sail"]\n' "$@" >"$arm/names.json"
    proof_archive strings "$arm/src/$1.sail" "$arm/src/$2.sail" "$arm/src/$3.sail" "$arm/src/$4.sail" \
        >"$arm/texts.json"
    rows "$tmp/request" map "$arm/names.json" '["$","$texts/{@}"]' texts "$arm/texts.json"
    proof_call "$tmp/source" execution_abi source "$tmp/request"
    proof_json "$tmp/source" /0 >"$arm/declarations.json"
    proof_json "$tmp/source" /2 >"$arm/offsets.json"
    proof_json "$tmp/source" /1 >"$arm/callers.json"
}

# arm_shapes reads the encodings of all decoders into $arm/shapes.json.
arm_shapes() {
    [ ! -e "$arm/shapes.json" ] || return 0
    arm_bodies
    proof_call "$tmp/shapes" dispatch_formals source "$arm/names.json" "$arm/src/instrs32.sail" \
        "$arm/src/instrs64.sail" "$arm/src/instrs64_sve.sail" "$arm/src/instrs64_sme.sail"
    [ "$(proof_archive count "$tmp/shapes")" = 3939 ] || proof_die 'uncovered Sail decoder declaration'
    mv "$tmp/shapes" "$arm/shapes.json"
}

# arm_model authenticates and indexes the generated C model.
arm_model() {
    [ ! -e "$arm/spans.json" ] || return 0
    mkdir -p "$arm"
    if given model; then generated=$(option model)
    else generated=$(option arm)/compiler/fixed/arm-v9.4-a/c/armv9.c
    fi
    proof_archive read "$generated" 536870912 "$model" >"$arm/model.c" || exit 1
    proof_call "$tmp/spans" compiler_views index "$arm/model.c"
    mv "$tmp/spans" "$arm/spans.json"
}

# pieces OUTPUT ROWS cuts the definitions named in [label, symbol] rows.
pieces() { arm_model; rows "$1" cut "$arm/model.c" "$arm/spans.json" "$2"; }

# same_text EXPECTED ACTUAL compares two C bodies up to local names.
same_text() { proof_call "$tmp/mapping" compiler_views mapping "$1" "$2"; }

formals_parent() {
    [ -d "$parent/formals" ] ||
        proof_pinned formals "$(option arm)/compiler/execution-formals" "$signatures"
}
dispatch_parent() {
    [ -d "$parent/dispatch" ] ||
        proof_pinned dispatch "$(option arm)/compiler/formals" "$(proof_value "$stages" /formals/dispatch)"
}

# syntax MODE TEXTS OUTPUT reads at most 128 bodies at a time. Each body
# has its own line numbers and its own branch stack.
syntax() {
    total=$(proof_archive count "$2")
    start=0
    rm -rf "$tmp/syntax"
    mkdir "$tmp/syntax"
    while [ "$start" -lt "$total" ]; do
        rows "$tmp/part" slice "$2" "$start" 128
        size=$(proof_archive count "$tmp/part")
        rows "$tmp/lines" lines "$tmp/part" '"$"'
        label=$(printf '%06d' "$start")
        proof_call "$tmp/syntax/$label" decoder_syntax "$1" "$tmp/lines"
        replied=$(grep -c '' "$tmp/syntax/$label")
        [ "$replied" = "$size" ] || proof_die 'decoder syntax batch length'
        start=$((start + 128))
    done
    rows "$3" unlines "$tmp/syntax"/*
}

# library stages the pinned Sail runtime below $work/lib.
library() {
    [ ! -d "$work/lib" ] || return 0
    proof_reader sail_library
    SAIL_LIBRARY=$reader sh "$here/sail_library/stage.sh" "$(option packet)/inputs/releases/sail-0.19.tbz" "$work/lib" \
        >/dev/null || proof_die 'different bytes for sail-0.19.tbz or staging failure'
}
runtime_hash=$(proof_value "$stages" /operands/runtime)
checked_runtime() {
    library
    proof_archive read "$work/lib/sail.c" 2097152 "$runtime_hash" >"$tmp/sail.c" || exit 1
}
# The profile of the runtime functions that generated C calls.
runtime() {
    library
    arm_inputs
    proof_call "$1" operand_atoms runtime "$work/lib/sail.c" "$work/lib/sail.h" "$arm/src/prelude.sail"
}
write_runtime() {
    checked_runtime
    proof_call "$tmp/runtime" write_traces runtime "$tmp/sail.c"
}

# report pretty|compact verified|validated MEMBER JOBS [COUNT REASON] <STATISTICS
# Finish a proof that has no false claims. `verified` is the count of the
# dispatch reader, `validated` that of the audit reader. MEMBER names the
# count in the report.
report() {
    cat >"$work/statistics.json"
    report_pin=$(plan report)
    given archive || given lean-bin || proof_die "supply --lean-bin for ${replay:-fresh proof replay}"
    lean_logs "$data" "$4"
    # Compare a native trial after the proof replay and before its audit.
    [ -z "${trapped:-}" ] || trap_count
    if [ -n "${expected:-}" ]; then
        cmp -s "$expected" "$data/${observed:-observed.bin}" || proof_die "$mismatch"
    fi
    if [ "$2" = verified ]; then
        proof_archive modules "$data" >"$tmp/modules.json"
        proof_call "$tmp/audited.json" dispatch_links verified "$tmp/modules.json" "$work/logs.json"
        audited=$(cat "$tmp/audited.json")
    else
        proof_validate "$data" "$work/logs"
        printf '%s' "$audited" >"$tmp/audited.json"
    fi
    [ -z "${5:-}" ] || [ "$audited" = "$5" ] || proof_die "$6"
    proof_archive seal "$1" "$data" "$work/statistics.json" logs "$work/logs.json" \
        "$3" "$tmp/audited.json" >/dev/null || exit 1
    deliver
}

# Modules of an authenticated parent, without the other files.
modules_of() { for name do cp "$parent/$from/$name.lean" "$data/" || exit 1; done; }

# immediate_sources reads the helpers of immediate operands into
# $work/immediate/{sail,c,orders}.json.
immediate_sources() {
    arm_inputs
    arm_model
    mkdir "$work/immediate"
    proof_json "$programs" /immediate >"$tmp/request"
    proof_call "$tmp/sources" reply_rows helper-sources "$tmp/request" "$arm/text" "$arm/model.c"
    proof_json "$tmp/sources" /0 >"$work/immediate/sail.json"
    proof_json "$tmp/sources" /1 >"$work/immediate/orders.json"
    proof_json "$programs" /immediate_enums >"$tmp/enums"
    proof_archive lines "$tmp/enums" >"$tmp/expected"
    project lookup-names "$tmp/actual" "$work/immediate/orders.json"
    cmp -s "$tmp/expected" "$tmp/actual" || proof_die 'unexpected immediate enums'
    rows "$tmp/labels" one '["$!chain",["$!each",["$!chain","$p/immediate","$p/immediate_extra"],
        ["$",["$!text","z","$"]]],[["","zReservedEncoding"]]]' p "$programs"
    pieces "$tmp/bodies" "$tmp/labels"
    text "$tmp/bodies" / >"$tmp/actual"
    same_text "$here/reply_rows/reserved.c.in" "$tmp/actual"
    rows "$work/immediate/c.json" one '["$!object",["$!where",["$!entries","$b"],
        ["$!not",["$!equal","$/0",""]]]]' b "$tmp/bodies"
}

# operand_rows MODE ROWS OUTPUT makes one observation for each row.
operand_rows() {
    proof_call "$3" operand_sources "$1" "$2"
    same_count "$3" "$2" 'missing operand observations'
}

# events MODE LISTS OUTPUT classifies the events of at most 128 decoders
# at a time.
events() {
    total=$(proof_archive count "$2")
    start=0
    rm -rf "$tmp/events"
    mkdir "$tmp/events"
    while [ "$start" -lt "$total" ]; do
        rows "$tmp/part" slice "$2" "$start" 128
        label=$(printf '%06d' "$start")
        proof_call "$tmp/events/$label" inner_events "$1" "$tmp/part" "$here/inner_events/events.json"
        same_count "$tmp/events/$label" "$tmp/part" 'missing decoder events'
        start=$((start + 128))
    done
    rows "$3" gather "$tmp/events"/*
}
lines_of() { rows "$2" map "$1" '["$!lines","$"]'; }

# decoder_bindings DIRECTORY [predicate]
# Read the assignments of several decoders. The directory holds parallel
# arrays: bodies (Sail texts), fields (C name to bit range) and scans (the
# expanded C text and its guards). It receives sails and targets, the raw
# observations, and flows, the C assignments with their guards.
decoder_bindings() {
    operand_rows "${2:-sail}" "$1/bodies" "$1/sails"
    rows "$1/request" map "$1/scans" '["$/0",["$!merge",
        ["$!object",["$!each",["$!entries","$f/{@}"],["$/0","$/1/1"]]],"$s/{@}/0"]]' \
        f "$1/fields" s "$1/sails"
    operand_rows target "$1/request" "$1/targets"
    rows "$1/flows" map "$1/request" '["$/1",
        ["$!object",["$!each",["$!entries","$t/{@}/0"],["$/0",["$/1",
            ["$!default","$t/{^@}/1/{/0}",[]],["$!default","$t/{^@}/2/{/0}",[]]]]]],
        "$c/{@}/1",["$!lines","$/0"]]' t "$1/targets" c "$1/scans"
}

# conditions MODE RECORDS OUTPUT [TAGS] resolves predicates. Each record is
# one line of the request and of the reply.
conditions() {
    asked=$(proof_archive count "$2")
    if [ "$asked" = 0 ]; then echo '[]' >"$3"; return; fi
    rows "$tmp/records.lines" lines "$2" '"$"'
    proof_call "$tmp/replies.lines" predicate_terms "$1" "$tmp/records.lines" ${4:+"$4"}
    replied=$(grep -c '' "$tmp/replies.lines")
    [ "$replied" = "$asked" ] || proof_die 'predicate batch length'
    rows "$3" unlines "$tmp/replies.lines"
}

# projections HISTORIES OUTPUT gives a trace and its sorted needs each.
projections() {
    proof_call "$tmp/projected" write_traces project "$1"
    same_count "$tmp/projected" "$1" 'missing write projection'
    rows "$2" map "$tmp/projected" '["$/0",["$!sort","$/1"]]'
}

selector() { proof_call "$3" length_selectors "$1" "$2"; }

# scalar_guard GATE SAIL C CONTROLS OUTPUT checks one immediate guard.
# SAIL and C are files with one JSON string. OUTPUT is [gate, error, digest].
scalar_guard() {
    printf '"%s"' "$1" >"$tmp/gate"
    printf '%s' "$4" >"$tmp/flag"
    proof_archive array "$tmp/gate" "$2" "$3" "$tmp/flag" >"$tmp/guard.in"
    proof_call "$tmp/guard" scalar_forms guard "$tmp/guard.in" "$here/scalar_forms/guards.json"
    scalar_match "$tmp/guard" /1 /2 3
    rows "$5" one '["$g","$r/0",["$!digest","$r/2"]]' g "$tmp/gate" r "$tmp/guard"
}

# scalar_match FILE EXPECTED ACTUAL FIRST compares the texts at two
# pointers. The array elements from FIRST on are changed copies of the
# actual text and must differ.
scalar_match() {
    text "$1" "$2" >"$tmp/expected"
    text "$1" "$3" >"$tmp/actual"
    same_text "$tmp/expected" "$tmp/actual"
    if [ -n "${2%/*}" ]; then last=$(proof_archive count "$1" "${2%/*}")
    else last=$(proof_archive count "$1")
    fi
    change=$4
    while [ "$change" -lt "$last" ]; do
        text "$1" "${2%/*}/$change" >"$tmp/changed"
        proof_attempt same_text "$tmp/expected" "$tmp/changed"
        [ "$status" != 0 ] || proof_die 'accepted changed scalar C body'
        change=$((change + 1))
    done
}

# write_feature FILE requires the one accepted definition of FP16 support.
write_feature() { proof_call "$tmp/feature" write_traces feature "$1"; }

# reject LABEL COMMAND... adds a refused change to $tmp/rejected.
reject() {
    label=$1
    shift
    proof_attempt "$@"
    [ "$status" != 0 ] || proof_die "accepted $label"
    printf '%s\n' "$label" >>"$tmp/rejected"
}
coverage() { proof_call "$tmp/coverage" predicate_terms coverage "$1"; }

# lexical_contexts DIRECTORY [predicate]
lexical_contexts() {
    syntax sail "$1/bodies" "$1/paths"
    syntax c "$1/codes" "$1/scans"
    decoder_bindings "$1" "${2:-sail}"
    rows "$1/contexts" map "$1/flows" '["$","$f/{@}","$s/{@}/2","$s/{@}/1","$p/{@}/1"]' \
        f "$1/fields" s "$1/sails" p "$1/paths"
}

# constructors ENUMS OUTPUT REASON maps each C constructor to its type and
# its position. Names must be unique across the types.
constructors() {
    rows "$tmp/constructors" one '["$!flatten",["$!each",["$!entries","$e"],
        ["$!each","$/1",[["$!encode","$"],["$^/0","$@"]]]]]' e "$1"
    holds "$3" '["$!equal",["$!size",["$!set","$t/*/0"]],"$t/#"]' t "$tmp/constructors"
    rows "$2" one '["$!object","$t"]' t "$tmp/constructors"
}
