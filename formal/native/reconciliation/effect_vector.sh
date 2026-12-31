#!/bin/sh
# Qualify the SVE integer vector bodies and compose them with the exact
# reached calls. The readers named below check each table. This script
# passes their documents on, runs the fixed object and Lean, and compares
# the archive.
set -eu
# Bash ignores a failure inside $( ) unless it follows POSIX.
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() {
    echo 'usage: effect_vector.sh --packet DIR --arm DIR --root DIR --operands DIR --inner DIR OUTPUT'
    echo '       effect_vector.sh (--run-predicate | --run-remaining) --packet DIR --arm DIR --root DIR'
    echo '                        --operands DIR --inner DIR --vector DIR [OBJECT] OUTPUT'
    echo '       effect_vector.sh --run-trials --packet DIR --arm DIR --vector DIR [OBJECT]'
    echo '                        (--archive DIR | --out DIR)'
    echo '       effect_vector.sh --run-search --packet DIR --arm DIR --inner DIR [OBJECT] OUTPUT'
    echo 'OUTPUT is --archive DIR, or --out DIR --lean-bin DIR. [--jobs N] applies to the first two forms.'
    echo 'OBJECT is --object FILE --gmp DIR [--clang FILE], as needed with --out.'
}
# shellcheck source=effect_host.sh
. "$here/effect_host.sh"
stage=$work/stage
data=$work/data
mkdir "$stage"
plan=$here/effect_vectors/plan.json
tables=$here/vector_tables
search=$here/effect_programs/pnext.json
model=$(stage_pin formals/model)
signatures=$(stage_pin formals/report)
vector_pin() { proof_value "$plan" "/$1/report"; }

stage_options() {
    host_options 'packet arm root operands inner vector object gmp clang lean-bin jobs out archive' '' \
        'packet arm root operands inner' "$@"
}

lean_option() {
    if [ -n "$opt_out" ] && [ -z "$opt_lean_bin" ] || [ -z "$opt_out" ] && [ -n "$opt_lean_bin" ]; then
        proof_die 'use --lean-bin with --out'
    fi
}

# each OUTPUT FOLDER refuse|keep MODE [FILE]
# Run a reader on the files 00000, 00001, ... of FOLDER, four at a time,
# and write one reply a line. `keep` leaves null for a refused request. The
# mode `syntax` reads a C definition with the key of the same number in
# FOLDER.keys. The other modes belong to vector_reader.
each() {
    if [ "$4" = syntax ]; then proof_reader helper_syntax; else proof_reader vector_reader; fi
    (cd "$2" && find . -name '[0-9]*' ! -name '*.*' | sort | sed 's|^\./||' | xargs -n 32 -P 4 sh -c '
        bin=$0 refused=$1 mode=$2 more=$3
        shift 3
        for name do
            if [ "$mode" = syntax ]; then set -- "$PWD.keys/$name" "$name"
            else set -- "$mode" "$name" ${more:+"$more"}; fi
            code=0
            "$bin" "$@" >"$name.out" 2>"$name.log" || code=$?
            if [ "$code" = 0 ] && [ -s "$name.out" ]; then continue; fi
            if [ "$refused:$code" = keep:1 ]; then echo null >"$name.out" || exit 255; continue; fi
            if [ -s "$name.log" ]; then cat "$name.log" >&2; else echo "invalid Core inputs" >&2; fi
            exit 255
        done' "$reader" "$3" "$4" "${5:-}") 2>"$work/reason" ||
        { grep -v '^xargs: ' "$work/reason" >&2; exit 1; }
    find "$2" -name '*.out' | sort | xargs awk 1 >"$1"
}
# requests LINES writes each line to a numbered file of $folder.
requests() {
    folder=$(mktemp -d "$work/tmp/each.XXXXXX")
    awk -v folder="$folder" '{name=sprintf("%s/%05d",folder,NR-1); print >name; close(name)}' "$1"
}
# definitions KEYS TEXTS prepares C definitions for the syntax reader.
definitions() {
    folder=$(mktemp -d "$work/tmp/each.XXXXXX")
    mkdir "$folder.keys"
    proof_call "$folder.count" json_packets texts "$1" "$folder.keys"
    proof_call "$folder.count" json_packets texts "$2" "$folder"
}
clean() { rm -rf "${folder:?}" "${folder:?}.keys" "${folder:?}.count"; }

# read_sail OUTPUT EXAMPLES refuse|keep: the transfer of each Sail body.
read_sail() {
    jq -c '[.[1],.[2],.[4]]' "$2" >"$1.requests"
    requests "$1.requests"
    each "$1" "$folder" "$3" vector-s
    clean
    rm "$1.requests"
}
# read_c OUTPUT EXAMPLES refuse|keep: [transfer, cost, conversions] of C.
read_c() {
    jq -c -s 'map(.[0])' "$2" >"$1.keys"
    jq -c -s 'map(.[3])' "$2" >"$1.texts"
    definitions "$1.keys" "$1.texts"
    each "$1.syntax" "$folder" "$3" syntax
    clean
    jq -c -n --slurpfile rows "$2" --slurpfile syntax "$1.syntax" '[$rows,$syntax]|transpose[]|
        if .[1]==null then null else [.[0][4]]+.[1] end' >"$1.requests"
    requests "$1.requests"
    each "$1" "$folder" "$3" vector-c
    clean
    rm "$1.keys" "$1.texts" "$1.syntax" "$1.requests"
}

# parents of the modules that every vector stage repeats
inner_modules() {
    for key in completion selected; do proof_pinned "$key" "$opt_inner/$key" "$(stage_pin "$key/report")"; done
    mkdir "$stage/modules"
    for module in "$parent/completion"/*.lean "$parent/selected"/*.lean; do
        [ -e "$module" ] || continue
        name=${module##*/}
        if [ -e "$stage/modules/$name" ] && ! cmp -s "$module" "$stage/modules/$name"; then
            proof_die "changed parent $name"
        fi
        cp "$module" "$stage/modules/$name"
    done
}

# Authenticate the parents that supply the call sites and their operands.
site_parents() {
    proof_pinned formals "$opt_arm/compiler/execution-formals" "$signatures"
    proof_pinned sites "$opt_operands/sites" "$(stage_pin sites/report)"
}
operand_parents() {
    proof_pinned closure "$opt_operands/closure" "$(stage_pin sites/parents/closure)"
    proof_pinned plain "$opt_root/execution-operands" "$(stage_pin operands/report)"
}
arm_inputs() {
    cp "$parent/formals/signatures.json" "$stage/signatures.json"
    arm_sources "$opt_packet" "$stage"
    effect_declarations "$stage"
    arm_model "$opt_arm" "$stage"
}

# Read every selected body in both languages and project the lanes.
vector_rows() {
    arm_inputs
    proof_call "$stage/keys" effect_vectors candidates "$plan" "$stage/declarations.json" "$stage/signatures.json"
    proof_call "$stage/c.json" joint_build bodies "$stage/keys" "$stage/original.spans" "$stage/original.c"
    proof_call "$stage/table" json_packets rows "$stage/keys" - "$stage/declarations.json#/4" \
        "$stage/declarations.json#/3" "$stage/c.json" "$stage/signatures.json#/parameters"
    proof_call "$stage/examples" json_packets lines "$stage/table"
    read_sail "$stage/sail" "$stage/examples" refuse
    read_c "$stage/generated" "$stage/examples" refuse
    proof_call "$stage/table" json_packets rows "$stage/keys" "$stage/signatures.json#/parameters" \
        "$stage/signatures.json#/finite" "+$stage/sail" "+$stage/generated#/0" "+$stage/generated#/2"
    proof_call "$stage/projected" vector_projection "$stage/table" "$here/vector_projection/operations.json"
    proof_call "$stage/rows" effect_vectors rows "$stage/keys" "$stage/signatures.json" \
        "$stage/declarations.json" "$stage/c.json" "$stage/sail" "$stage/generated" "$stage/projected"
}

vector_calls() {
    operand_parents
    for module in "$parent/sites"/*.lean; do
        [ -e "$module" ] || continue
        cmp -s "$module" "$stage/modules/${module##*/}" || proof_die 'different site modules'
    done
    for name in ExecutionRows ExecutionOperands; do
        cmp -s "$parent/plain/$name.lean" "$stage/modules/$name.lean" || proof_die 'different ordinary operands'
    done
    proof_call "$stage/calls" effect_vectors bind "$plan" "$stage/signatures.json" "$stage/keys" \
        "$parent/sites/labels.json" "$parent/sites/sites.json" "$parent/formals/sites.json" \
        "$parent/closure/programs.json" "$parent/plain/positions.json"
}

# Every edit must be refused or give another transfer. The changes have
# [number, in Sail, label, text] and `changed` one reply for each of them.
vector_changes() {
    proof_call "$stage/edits" effect_vectors edits "$stage/keys" "$stage/declarations.json" "$stage/c.json"
    jq -c --slurpfile rows "$stage/examples" 'select(.[1])|.[3] as $text|$rows[.[0]]|.[1]=$text' \
        "$stage/edits" >"$stage/sail.edits"
    jq -c --slurpfile rows "$stage/examples" 'select(.[1]|not)|.[3] as $text|$rows[.[0]]|.[3]=$text' \
        "$stage/edits" >"$stage/c.edits"
    read_sail "$stage/sail.changed" "$stage/sail.edits" keep
    read_c "$stage/c.changed" "$stage/c.edits" keep
    interleave
    proof_call "$stage/controls" effect_vectors verdict 'accepted mutation ' "$stage/edits" "$stage/changed" "$stage/sail"
}
interleave() {
    jq -c '.[1]' "$stage/edits" | awk -v sail="$stage/sail.changed" -v c="$stage/c.changed" '
        {file = ($0=="true") ? sail : c; if ((getline reply <file) != 1) exit 1; print reply}' >"$stage/changed" ||
        proof_die 'missing changed projection'
}

vector() {
    stage_options "$@"
    [ -z "$opt_vector" ] || misuse 'use --vector with --run-predicate or --run-remaining'
    lean_option
    inner_modules
    site_parents
    [ "$(proof_value "$parent/sites/report.json" /signatures) $(proof_value "$parent/sites/report.json" /model)" = \
        "$signatures $model" ] || proof_die 'model binding'
    vector_rows
    vector_calls
    cp "$stage/modules"/*.lean "$data/"
    proof_place "$here/VectorEffect.lean" VectorEffect.lean
    proof_call "$data/VectorEffectRows.lean" vector_tables vector "$stage/rows" "$stage/calls" \
        "$parent/closure/programs.json" "$tables/Rows.lean.in"
    proof_place "$here/VectorEffectCompletion.lean" VectorEffectCompletion.lean
    vector_changes
    printf '{"model":"%s","signatures":"%s","parents":{"completion":"%s","selected":"%s"},"sites":"%s","ordinary":"%s"}\n' \
        "$model" "$signatures" "$(stage_pin completion/report)" "$(stage_pin selected/report)" \
        "$(stage_pin sites/report)" "$(stage_pin operands/report)" >"$stage/ids"
    proof_call "$stage/reply" effect_vectors summary "$stage/ids" "$stage/rows" "$stage/calls" "$stage/controls"
    proof_split "$stage/reply" "$stage/tables" "$stage/report"
    spread "$stage/tables" "$data"
    proof_json "$plan" /vector >"$stage/plan"
    # The words separate the counts of the last line.
    # shellcheck disable=SC2046
    seal_report "$(vector_pin vector)" "$stage/report" "$stage/plan" "${opt_jobs:-2}" 'Vector effects' \
        $(jq -r '"\(.targets) targets \(.calls) sites \(.positions) arguments"' "$stage/report")
}

# Run the driver with the fixed object. The result is $stage/observed.
launch() {
    if [ -z "$opt_object" ] || [ -z "$opt_gmp" ]; then proof_die "$1"; fi
    boot_link "$opt_packet" "$opt_object" "$opt_gmp" "${opt_clang:-/usr/bin/clang}" features \
        "$data/driver.c" "$stage/inputs" "$stage/observed"
}
recorded() {
    take "$opt_archive/report.json" "$stage/recorded" 1048576 "$1"
    linked=$(proof_value "$stage/recorded" /executable)
}

# The first records of a run are the traps of each disabled target.
separate() {
    border=$((($(archive_answer count "$stage/rows")+1)*42*8))
    head -c "$border" "$stage/observed" >"$data/$1"
    tail -c "+$((border+1))" "$stage/observed" >"$data/observed.bin"
}

run_trials() {
    host_options 'packet arm vector object gmp clang archive out' '' 'packet arm vector' "$@"
    proof_pinned vector "$opt_vector" "$(vector_pin vector)"
    cp "$parent/vector/rows.json" "$stage/rows"
    rows=$(archive_answer count "$stage/rows")
    if [ "$(proof_value "$parent/vector/report.json" /model)" != "$model" ] || [ "$rows" != 281 ] ||
        [ "$(proof_json "$parent/vector/report.json" /targets)" != 281 ]; then
        proof_die 'different proof inputs'
    fi
    take "$opt_arm/compiler/fixed/arm-v9.4-a/c/armv9.c" "$stage/original.c" 536870912 "$model"
    trial_harness vector "$stage/original.c" "$stage/rows" "$data/driver.c"
    runtime_facts "$opt_packet" "$stage"
    trial_records vector "$stage/rows" "$stage"
    if [ -n "$opt_archive" ]; then
        recorded "$(vector_pin trials)"
        take "$opt_archive/traps.bin" "$data/traps.bin" 1048576
        take "$opt_archive/observed.bin" "$data/observed.bin" 16777216
    else
        launch '--out needs --object and --gmp'
        separate traps.bin
    fi
    proof_call "$stage/results" vector_tables verify-vector "$stage/labels" "$stage/expected" \
        "$data/observed.bin" "$data/traps.bin"
    [ "$(proof_json "$stage/results" /targets)" = "$rows" ] || proof_die 'incomplete trials'
    calls=$(archive_answer count "$stage/labels")
    printf '{"vector":"%s","model":"%s","object":"%s","calls":%s,"disabled":%s,"inputs":"%s","executable":"%s"}\n' \
        "$(vector_pin vector)" "$model" "$(proof_value "$effect_plan" /object)" "$calls" "$rows" \
        "$(sha "$stage/inputs")" "$linked" >"$stage/facts"
    json "$stage/runtime.json" '{"runtime":$1}' "$stage/runtime"
    proof_call "$stage/report" json_packets merge "$stage/results" "$stage/facts" "$stage/runtime.json"
    identity=$(archive_answer seal compact "$data" "$stage/report")
    echo "Vector native $identity $calls enabled, $rows disabled, $(archive_answer count "$stage/results" /controls) controls"
    deliver "$(vector_pin trials)"
}

# Regenerate the rows of a later stage from independent Sail and C readers.
specialized() {
    kind=$1
    site_parents
    operand_parents
    proof_pinned vector "$opt_vector" "$(vector_pin vector)"
    inner_modules
    for module in "$stage/modules"/*.lean; do
        cmp -s "$module" "$parent/vector/${module##*/}" || proof_die "changed dependency $(basename "$module" .lean)"
    done
    for module in "$parent/sites"/*.lean; do
        [ -e "$module" ] || continue
        cmp -s "$module" "$parent/vector/${module##*/}" || proof_die 'operand inventory'
    done
    cp "$parent/vector"/*.lean "$data/"
    arm_inputs
    if [ "$kind" = predicate ]; then proof_call "$stage/catalog" vector_reader catalog
    else echo null >"$stage/catalog"; fi
    base=$(source_file src/v8_base.sail)
    proof_call "$stage/keys" effect_vectors select "$kind" "$plan" "$parent/vector/targets.json" \
        "$stage/signatures.json" "$stage/declarations.json" "$stage/catalog" "$base" "$stage/original.c"
    proof_call "$stage/c.json" joint_build bodies "$stage/keys" "$stage/original.spans" "$stage/original.c"
    proof_call "$stage/table" json_packets rows "$stage/keys" - "$stage/declarations.json#/4" \
        "$stage/declarations.json#/3" "$stage/c.json" "$stage/signatures.json#/parameters" \
        "?$stage/signatures.json#/finite/imm"
    proof_call "$stage/examples" json_packets lines "$stage/table"
    stage_sail "$stage/sources" "$stage/examples" refuse
    stage_c "$stage/generated" "$stage/examples" refuse
    proof_call "$stage/rows" effect_vectors stage-rows "$stage/keys" "$stage/signatures.json" \
        "$stage/declarations.json" "$stage/c.json" "$stage/sources" "$stage/generated"
    programs=$parent/closure/programs.json
    proof_call "$stage/calls" vector_tables "select-$kind" "$stage/rows" "$parent/sites/labels.json" \
        "$parent/sites/sites.json" "$parent/plain/positions.json" "$programs"
    if [ "$kind" = predicate ]; then family=PredicateEffect; else family=RemainingEffect; fi
    proof_place "$here/$family.lean" "$family.lean"
    proof_call "$data/${family}Rows.lean" vector_tables "$kind" "$stage/rows" "$stage/calls" "$programs" \
        "$tables/Rows.lean.in"
    if [ "$kind" = predicate ]; then
        sed 's/VectorEffect/PredicateEffect/g' "$data/VectorEffectCompletion.lean" >"$data/PredicateEffectCompletion.lean"
        return
    fi
    proof_call "$stage/guards" vector_tables extension-guards "$stage/rows" "$stage/instructions.3"
    proof_call "$stage/ordinary" effect_vectors ordinary "$stage/rows" "$stage/calls" "$programs"
    ranges=$here/ordinary_ranges
    proof_call "$data/RemainingRangeRows.lean" ordinary_ranges "$stage/ordinary" "$ranges/Ticket.lean.in" \
        "$ranges/evidence.json" "$ranges/RemainingRangeRows.lean.in"
    for name in RemainingEffectCompletion RemainingRanges RemainingBound RemainingSelectors; do
        proof_place "$here/$name.lean" "$name.lean"
    done
}

# The Sail readers name one transfer. Quote the name as a JSON line.
stage_sail() {
    if [ "$kind" = predicate ]; then jq -c '[.[1],.[2],.[4]]' "$2" >"$1.requests"
    else jq -c '[.[2],.[1]]' "$2" >"$1.requests"; fi
    requests "$1.requests"
    if [ "$kind" = predicate ]; then each "$1.names" "$folder" "$3" source
    else each "$1.names" "$folder" "$3" source-sve "$here/vector_reader/Remaining.json"; fi
    clean
    sed 's/^[A-Za-z0-9_]*$/"&"/; s/^"null"$/null/' "$1.names" >"$1"
    rm "$1.names" "$1.requests"
}
# Normalize the flag or store calls before the common C syntax reader.
stage_c() {
    jq -c -s 'map(.[0])' "$2" >"$1.keys"
    jq -c -s 'map(.[3])' "$2" >"$1.texts"
    definitions "$1.keys" "$1.texts"
    first=$folder
    if [ "$kind" = predicate ]; then each "$1.ready" "$folder" "$3" prepare
    else each "$1.ready" "$folder" "$3" prepare-sve; fi
    mkdir "$first/next"
    mv "$first.keys" "$first/next.keys"
    : >"$1.stores"
    for file in "$first"/[0-9]*.out; do
        name=$(basename "$file" .out)
        if [ "$kind" = predicate ] || [ "$(cat "$file")" = null ]; then
            echo null >>"$1.stores"
            cp "$file" "$first/next/$name"
            continue
        fi
        case $(head -c 1 "$file") in
        0) echo false >>"$1.stores" ;;
        1) echo true >>"$1.stores" ;;
        *) [ "$3" = keep ] || proof_die 'missing store mode'
            echo null >>"$1.stores"
            echo null >"$first/next/$name"
            continue ;;
        esac
        tail -c +2 "$file" >"$first/next/$name"
    done
    each "$1.syntax" "$first/next" "$3" syntax
    rm -rf "$first" "$first.count"
    jq -c -n --slurpfile rows "$2" --slurpfile syntax "$1.syntax" --slurpfile stores "$1.stores" '
        [$rows,$syntax,$stores]|transpose[]|if .[1]==null then null
        else [.[0][4]]+.[1]+(if .[2]==null then [] else [.[2],.[0][5]] end) end' >"$1.requests"
    requests "$1.requests"
    if [ "$kind" = predicate ]; then each "$1" "$folder" "$3" generated
    else each "$1" "$folder" "$3" generated-sve; fi
    clean
    rm "$1.keys" "$1.texts" "$1.ready" "$1.syntax" "$1.stores" "$1.requests"
}

stage_changes() {
    proof_call "$stage/table" effect_vectors stage-bodies "$stage/keys" "$stage/declarations.json" \
        "$stage/c.json" "$stage/rows" "$stage/catalog"
    proof_call "$stage/edits" vector_tables "changes-$kind" "$stage/table"
    jq -c --slurpfile rows "$stage/examples" 'select(.[1])|.[3] as $text|$rows[.[0]]|.[1]=$text' \
        "$stage/edits" >"$stage/sail.edits"
    jq -c --slurpfile rows "$stage/examples" 'select(.[1]|not)|.[3] as $text|$rows[.[0]]|.[3]=$text' \
        "$stage/edits" >"$stage/c.edits"
    stage_sail "$stage/sail.changed" "$stage/sail.edits" keep
    stage_c "$stage/c.changed" "$stage/c.edits" keep
    interleave
    proof_call "$stage/controls" effect_vectors verdict 'unnoticed ' "$stage/edits" "$stage/changed" "$stage/sources"
}

# flip FILE OFFSET prints FILE with the lowest bit of one byte changed.
flip() {
    span "$1" "$2" "$(($2+1))" >"$stage/byte" || exit 1
    byte=$(od -An -tu1 "$stage/byte") || exit 1
    [ -n "$byte" ] || proof_die 'missing trial byte'
    span "$1" 0 "$2"
    # The format is the octal escape of the changed byte.
    # shellcheck disable=SC2059
    printf "\\$(printf %03o "$((byte^1))")"
    tail -c "+$(($2+2))" "$1"
}
byte_controls() {
    last=$(($(wc -c <"$data/observed.bin")-1))
    if [ "$kind" = predicate ]; then set -- 0 'predicate bit' 31 'upper bits' 32 NZCV
    else set -- 0 'low byte' 255 'high byte' "$last" 'last byte'; fi
    while [ "$#" -gt 0 ]; do
        flip "$data/observed.bin" "$1" >"$stage/flipped"
        refuses vector_tables "verify-$kind" "$stage/sizes" "$stage/expected" "$stage/flipped" "$data/denied.bin" ||
            proof_die "accepted $2"
        jq -c --arg label "$2" '.[$label]=1' "$stage/controls" >"$stage/controls.next"
        mv "$stage/controls.next" "$stage/controls"
        shift 2
    done
}

observe() {
    kind=$1
    shift
    stage_options "$@"
    [ -n "$opt_vector" ] || misuse 'use --vector with --run-predicate or --run-remaining'
    lean_option
    pin=$(proof_value "$tables/stages.json" "/$kind/report")
    specialized "$kind"
    stage_changes
    trial_harness "$kind" "$stage/original.c" "$stage/rows" "$data/driver.c"
    trial_records "$kind" "$stage/rows" "$stage"
    runtime_facts "$opt_packet" "$stage"
    if [ -n "$opt_archive" ]; then
        recorded "$pin"
        if [ "$kind" = predicate ]; then limit=1048576; else limit=2097152; fi
        take "$opt_archive/observed.bin" "$data/observed.bin" "$limit"
        take "$opt_archive/denied.bin" "$data/denied.bin" 1048576
    else
        launch 'supply --object and --gmp'
        separate denied.bin
    fi
    jq -c '[(map(.[0])|unique|length),length]' "$stage/labels" >"$stage/sizes"
    proof_call "$stage/verified" vector_tables "verify-$kind" "$stage/sizes" "$stage/expected" \
        "$data/observed.bin" "$data/denied.bin"
    byte_controls
    printf '{"vector":"%s","model":"%s","signatures":"%s","object":"%s","executable":"%s"}\n' \
        "$(vector_pin vector)" "$model" "$signatures" "$(proof_value "$effect_plan" /object)" "$linked" >"$stage/facts"
    json "$stage/runtime.json" '{"runtime":$1}' "$stage/runtime"
    proof_call "$stage/ids" json_packets merge "$stage/facts" "$stage/runtime.json"
    proof_call "$stage/reply" effect_vectors stage-summary "$kind" "$stage/ids" "$stage/rows" "$stage/calls" \
        "$stage/controls" "$stage/labels" "$stage/inputs"
    proof_split "$stage/reply" "$stage/tables" "$stage/report"
    spread "$stage/tables" "$data"
    proof_json "$tables/stages.json" "/$kind" >"$stage/plan"
    if [ "$kind" = predicate ]; then label='Predicate effects'; else label='Remaining vector effects'; fi
    # shellcheck disable=SC2046
    seal_report "$pin" "$stage/report" "$stage/plan" "${opt_jobs:-2}" "$label" \
        $(jq -r '"\(.targets) targets \(.calls) sites \(.native) native trials"' "$stage/report")
}

# Project one body of the search target with the shared trace reader.
search_trace() {
    json "$stage/$1.texts" "{\"$target\":%1}" "$2"
    effect_trees "$1" "$stage/$1.texts" "$stage/$1.lines"
    effect_named "$stage/target" "$stage/$1.lines" "$stage/$1.tree"
    proof_call "$stage/$1.checked" effect_programs "search-$1" "$search" "$stage/$1.lines" "$2"
    effect_terms "$1" "$stage" "$stage/target" "$stage/$1.tree" "$stage/$1.terms"
    proof_json "$stage/$1.terms" /1 >"$3"
}

# The checks of one changed body.
search_control() {
    search_trace "$1" "$stage/changed" "$stage/after"
    proof_call "$stage/again" effect_programs search-bind "$search" "$stage/after" "$here/EffectSearch.lean"
}

search_program() {
    proof_call "$stage/body.sail" json_packets text "$stage/sail.json" "/$target"
    proof_call "$stage/body.c" json_packets text "$stage/c.json" "/$target"
    search_trace sail "$stage/body.sail" "$stage/left"
    search_trace c "$stage/body.c" "$stage/right"
    cmp -s "$stage/left" "$stage/right" || proof_die 'unmatched bodies'
    proof_call "$stage/bound" effect_programs search-bind "$search" "$stage/left" "$here/EffectSearch.lean"
    proof_call "$stage/edits" effect_programs search-edits "$search" "$stage/body.sail" "$stage/body.c"
    changes=$(archive_answer count "$search" /mutations)
    [ "$(archive_answer count "$stage/edits")" = "$changes" ] || proof_die 'missing changed body'
    i=0
    while [ "$i" -lt "$changes" ]; do
        if [ "$(proof_json "$search" "/mutations/$i/0")" = true ]; then language=c; else language=sail; fi
        proof_call "$stage/changed" json_packets text "$stage/edits" "/$i"
        control search_control "$language"
        [ "$accepted" = false ] || proof_die "accepted edit $(proof_value "$search" "/mutations/$i/1")"
        i=$((i+1))
    done
}

run_search() {
    host_options 'packet arm inner object gmp clang lean-bin archive out' '' 'inner packet arm' "$@"
    lean_option
    effect_inputs "$opt_packet" "$opt_arm" "$opt_inner" "$stage"
    target=$(proof_value "$search" /target)
    decoder=$(proof_value "$search" /decoder)
    printf '["%s"]\n' "$target" >"$stage/target"
    proof_json "$stage/signatures.json" "/$target" >"$stage/signature"
    jq -c '[to_entries[]|select(.value.file=="src/instrs64_sve.sail")|.key]' "$stage/signatures.json" >"$stage/sve"
    proof_call "$stage/table" json_packets rows "$stage/sve" - "$stage/sail.json" "$stage/c.json"
    proof_json "$parent/formals/sites.json" "/$decoder/calls" >"$stage/arguments"
    json "$stage/packet" '[$1,$2,$3,$4]' "$stage/table" "$stage/signature" "$stage/labels.json" "$stage/arguments"
    proof_call "$stage/selected" effect_programs search-inventory "$search" "$stage/packet"
    proof_place "$here/EffectProgram.lean" EffectProgram.lean
    proof_place "$here/EffectSearch.lean" EffectSearch.lean
    json "$stage/words" '{"names":$1/reads,"writes":$1/flags}' "$search"
    search_program
    json "$stage/tables" '{"sail":$1,"generated":$2,"symbols":$3/0,"actions":$3/1,"mutations":$4/mutations,
        "labels":$5,"arguments":$6,"targets":$7}' "$stage/left" "$stage/right" "$stage/bound" "$search" \
        "$stage/selected" "$stage/arguments" "$stage/target"
    spread "$stage/tables" "$data"
    proof_call "$stage/row" effect_programs search-driver "$search" "$stage/signature"
    json "$stage/rows" '[$1]' "$stage/row"
    trial_harness search "$stage/original.c" "$stage/rows" "$data/driver.c"
    proof_json "$stage/signature" /finite >"$stage/finite"
    trial_records search "$stage/finite" "$stage"
    runtime_facts "$opt_packet" "$stage"
    pin=$(proof_value "$search" /report)
    if [ -n "$opt_archive" ]; then
        take "$opt_archive/observed.bin" "$data/observed.bin" 1048576
        recorded "$pin"
    else
        launch 'supply the fixed --object and --gmp'
        cp "$stage/observed" "$data/observed.bin"
    fi
    proof_call "$stage/offsets" vector_tables verify-search "$stage/expected" "$data/observed.bin"
    sites=$(archive_answer count "$stage/arguments")
    printf '{"target":"%s","model":"%s","join":"%s","signatures":"%s","sail":"%s","c":"%s","sites":%s,"arguments":%s,"expressions":37,"changes":%s,"native":5120,"disabled":1,"inputs":"%s","object":"%s","executable":"%s"}\n' \
        "$target" "$model" "$(stage_pin join/report)" "$signatures" "$(sha "$stage/body.sail")" \
        "$(sha "$stage/body.c")" "$sites" "$(jq 'map(.[1]|length)|add // 0' "$stage/arguments")" "$changes" \
        "$(sha "$stage/inputs")" "$(proof_value "$effect_plan" /object)" "$linked" >"$stage/facts"
    json "$stage/observations" '{"outcomes":$1,"runtime":$2,"edits":$3}' "$stage/labels" "$stage/runtime" "$stage/offsets"
    proof_call "$stage/report" json_packets merge "$stage/facts" "$stage/observations"
    echo "Packed trials $(show "$stage/labels")"
    seal_report "$pin" "$stage/report" "$search" 1 ''
}

# The mode may stand anywhere among the options.
mode=vector
for option do
    shift
    case $option in
    --run-trials | --run-search | --run-predicate | --run-remaining)
        [ "$mode" = vector ] || misuse "argument $option: not allowed with another mode"
        mode=${option#--run-} ;;
    *) set -- "$@" "$option" ;;
    esac
done
case $mode in
vector) vector "$@" ;;
trials) run_trials "$@" ;;
search) run_search "$@" ;;
*) observe "$mode" "$@" ;;
esac
finished=yes
