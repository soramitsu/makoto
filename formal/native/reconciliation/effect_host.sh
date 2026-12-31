# Shared by the effect_*.sh hosts. Source this file after setting `here`.
#
#   effect_inputs PACKET ARM INNER DIR
#       Authenticate the interface and join archives and the Arm sources.
#       DIR receives sail.json and c.json, the bodies of every execution
#       target, sites.json and the generated model.
#   effect_parse DIR                       trees, operations and writes
#   effect_evidence DIR                    graph pairs and folded guards
#   effect_compare DIR KEYS                value and action traces
#   effect_programs DIR KEYS MODULE        their Lean programs
#   trial_harness, trial_records, runtime_facts
#       Drivers, requests and answers of the vector trials.
#   model_bodies, helper_tree, helper_program, paired_helpers
#       Generated definitions and the programs of the reply readers.
#   decoder_clauses, decoder_unit           decoder rows of both languages
#   boot_link PACKET OBJECT GMP CLANG NAME DRIVER INPUT OUTPUT [repaired]
#       Link and run an observer with the fixed Arm object.

# A caller that has sourced integrated_host.sh keeps its $work.
# shellcheck source=integrated_host.sh
command -v joint_stage >/dev/null || . "$here/integrated_host.sh"

stage_pin() { proof_value "$here/operand_audit/stages.json" "/$1"; }
effect_plan=$here/effect_tables/plan.json
effect_pin() { proof_value "$effect_plan" "/$1/report"; }

# Print a report as the earlier hosts did, in member order.
show() {
    jq -r 'def show: if type=="object" then "{"+(to_entries|map((.key|show)+": "+(.value|show))|join(", "))+"}"
        elif type=="array" then "["+(map(show)|join(", "))+"]"
        elif type=="string" then "\u0027"+.+"\u0027" else tostring end; show' "$1"
}

# spread FILE DIR writes each member of an object to DIR/NAME.json.
spread() {
    { printf '[' && cat "$1" && printf ']'; } >"$work/tables" || exit 1
    archive_answer tables "$work/tables" /0 "$2" >/dev/null || proof_die 'invalid tables'
    rm "$work/tables" || exit 1
}

effect_sources() {
    proof_pinned formals "$2/compiler/execution-formals" "$(stage_pin formals/report)"
    proof_pinned join "$3/join" "$(stage_pin join/report)"
    same "$(proof_value "$parent/join/report.json" /signatures)" "$(stage_pin formals/report)" ||
        proof_die 'unrelated sites'
    proof_call "$4/covered" effect_tables coverage "$effect_plan" "$parent/join/labels.json" \
        "$parent/formals/signatures.json"
    cp "$parent/formals/signatures.json" "$4/signatures.json" || exit 1
    cp "$parent/join/labels.json" "$4/labels.json" || exit 1
    proof_call "$4/keys.json" json_packets keys "$4/signatures.json"
    arm_sources "$1" "$4"
    effect_declarations "$4"
    proof_call "$4/bodies" json_packets rows "$4/keys.json" - "$4/declarations.json#/4"
    proof_call "$4/sail.json" json_packets object "$4/bodies"
}

# Each declaration is [file, name, signature, pattern, body].
effect_declarations() {
    set -- "$1" 'src/instrs32.sail' 'src/instrs64.sail' 'src/instrs64_sve.sail' 'src/instrs64_sme.sail'
    effect_folder=$1
    shift
    effect_list=
    effect_n=0
    for name do
        effect_n=$((effect_n+1))
        effect_file=$(source_file "$name" "$effect_folder") || exit 1
        cp "$effect_file" "$effect_folder/instructions.$effect_n" || exit 1
        effect_list="$effect_list,[\"$name\",%$effect_n]"
    done
    json "$effect_folder/instructions" "[${effect_list#,}]" "$effect_folder"/instructions.[1-4]
    proof_call "$effect_folder/source" execution_abi source "$effect_folder/instructions"
    proof_json "$effect_folder/source" /0 >"$effect_folder/declarations.json" || exit 1
}

effect_inputs() {
    effect_sources "$1" "$2" "$3" "$4"
    arm_model "$2" "$4"
    proof_call "$4/c.json" joint_build bodies "$4/keys.json" "$4/original.spans" "$4/original.c"
}

# effect_trees LANGUAGE TEXTS OUTPUT
# Read each body with the structured syntax reader, one line per name.
effect_trees() {
    trees=$(mktemp -d "$work/tmp/trees.XXXXXX") || exit 1
    proof_call "$trees/keys" json_packets texts "$2" "$trees"
    if [ "$1" = sail ]; then trees_mode=:effect-s; else trees_mode=:effect-c; fi
    printf %s "$trees_mode" >"$trees/mode" || exit 1
    proof_reader helper_syntax
    (cd "$trees" && find . -name '[0-9]*' >names && sort names >order && xargs -n 32 -P 4 sh -c '
        for name do
            { : >"$name.tree" && : >"$name.log"; } || exit 255
            code=0
            "$0" mode "$name" >"$name.tree" 2>"$name.log" || code=$?
            if [ "$code" != 0 ] || [ ! -s "$name.tree" ]; then
                [ "$code" != 1 ] || : >refused
                if [ -s "$name.log" ]; then cat "$name.log" >&2; else echo "invalid Core inputs" >&2; fi
                exit 255
            fi
            echo >>"$name.tree" || exit 255
        done' "$reader" <order) 2>"$work/reason" ||
        {
            grep -v '^xargs: ' "$work/reason" >&2
            [ ! -e "$trees/refused" ] || exit "${refusal_status:-1}"
            exit 1
        }
    find "$trees" -name '*.tree' >"$trees/names" || exit 1
    sort "$trees/names" >"$trees/order" || exit 1
    xargs cat <"$trees/order" >"$3" || exit 1
    rm -rf "$trees" || exit 1
}

# effect_named KEYS LINES OUTPUT turns aligned lines into an object.
effect_named() {
    proof_call "$3.rows" json_packets rows "$1" - "+$2"
    proof_call "$3" json_packets object "$3.rows"
    rm "$3.rows" || exit 1
}

# Parse every body and check the vocabulary that both languages share.
effect_parse() {
    effect_trees sail "$1/sail.json" "$1/sail.trees"
    effect_trees c "$1/c.json" "$1/c.trees"
    effect_words "$1"
}
effect_words() {
    proof_call "$1/words" effect_tables vocabulary "$effect_plan" "$1/signatures.json" \
        "$1/sail.trees" "$1/c.trees"
    effect_named "$1/keys.json" "$1/sail.trees" "$1/sail.tree"
    effect_named "$1/keys.json" "$1/c.trees" "$1/c.tree"
}

# Project the graph pairs and recheck every folded guard.
effect_evidence() {
    proof_call "$1/rows" json_packets rows "$1/keys.json" - "$1/signatures.json#/finite" \
        "+$1/sail.trees" "+$1/c.trees"
    json "$1/packet" '[$1/names,$1/writes,$2]' "$1/words" "$1/rows"
    proof_call "$1/projection" effect_flow project "$1/packet"
    proof_call "$1/evidence" effect_tables evidence "$1/signatures.json" "$1/sail.trees" "$1/projection"
    for name in graphs targets reductions pending; do
        proof_json "$1/evidence" "/$name" >"$1/$name" || exit 1
    done
    rm "$1/rows" "$1/packet" "$1/projection" || exit 1
}

# effect_terms LANGUAGE DIR KEYS TREES OUTPUT
# TREES is an object. OUTPUT.reply is the whole projection and OUTPUT has
# one line [trace, normalized, casts, wraps, narrow, guards, coverage] a key.
effect_terms() {
    proof_call "$5.rows" json_packets rows "$3" "$2/signatures.json" "$4"
    json "$5.packet" '[$1/names,$1/writes,$2]' "$2/words" "$5.rows"
    if [ "$1" = sail ]; then effect_mode=terms-s; else effect_mode=terms-c; fi
    proof_call "$5.reply" effect_flow "$effect_mode" "$5.packet"
    proof_call "$5" json_packets lines "$5.reply"
    [ "$(($(wc -l <"$5")))" = "$(archive_answer count "$3")" ] || proof_die 'missing value projection'
    rm "$5.rows" "$5.packet" || exit 1
}

# effect_compare DIR KEYS writes DIR/comparison, DIR/pairs and DIR/traces.
effect_compare() {
    effect_terms sail "$1" "$2" "$1/sail.tree" "$1/sail.terms"
    effect_terms c "$1" "$2" "$1/c.tree" "$1/c.terms"
    proof_call "$1/shared" effect_tables sources "$2" "$1/targets" "$1/graphs"
    proof_call "$1/rows" json_packets rows "$2" - "@$1/signatures.json#/parameters" \
        "$1/signatures.json#/file" "+$1/sail.terms#/1" "+$1/c.terms#/1" "+$1/c.terms#/2" \
        "+$1/c.terms#/3" "+$1/shared"
    json "$1/packet" '[$1,$2]' "$1/rows" "$1/labels.json"
    proof_call "$1/comparison" effect_scope compare "$1/packet"
    proof_call "$1/rows" json_packets rows "$2" "+$1/sail.terms#/1" "+$1/c.terms#/1"
    proof_call "$1/lines" json_packets lines "$1/rows"
    effect_named "$2" "$1/lines" "$1/pairs"
    proof_call "$1/rows" json_packets rows "$2" - "$1/pairs#/0"
    proof_call "$1/traces" json_packets object "$1/rows"
    rm "$1/rows" "$1/lines" "$1/packet" || exit 1
}

# effect_programs DIR KEYS MODULE writes the numbered programs and leaves
# [symbols, actions, programs, terms] in DIR/header.
effect_programs() {
    proof_call "$1/rows" json_packets rows "$2" - "$1/pairs"
    proof_call "$1/module" effect_programs programs "$1/rows" "$here/effect_programs/Programs.lean.in"
    parts "$1/module" "$1/header" "$3"
    rm "$1/rows" "$1/module" || exit 1
}

# A control gives a check a changed input and expects a refusal. Only the
# check can refuse: a reader that ends with status 1 or without a result, or
# `refuse`. A failed copy, a missing or crashed reader and a time limit are
# errors of the run and stop the driver.

# refuse REASON ends a check that may run inside a control.
refuse() {
    printf '%s\n' "$1" >&2
    exit "${refusal_status:-1}"
}

# unexpected STATUS REASON ends a check of a program that ran and gave a
# wrong answer. STATUS is its exit status or a word. A signal, which is also
# the end of a time limit, and a program that did not start are errors of
# the run.
unexpected() {
    case $1 in -* | 12[6-9] | 1[3-9]? | 2??) proof_die "$2" ;; esac
    refuse "$2"
}

# control COMMAND... runs a check on a changed input and sets `accepted`.
# $work/refusal has the reason of the refusal. No tool that the checks use
# ends with status 44.
control() {
    : >"$work/refusal" || exit 1
    set +e
    (set -e; refusal_status=44; proof_call() { control_call "$@"; }; "$@") >/dev/null 2>"$work/refusal"
    control_status=$?
    set -e
    case $control_status in
        0) accepted=true ;;
        44) accepted=false ;;
        *)
            cat "$work/refusal" >&2
            proof_die 'a control did not finish'
            ;;
    esac
}

# control_call replaces proof_call inside a control. The packets of a check
# are never wrong, so a refusal of their readers is an error too.
control_call() {
    control_reply=$1
    control_reader=$2
    shift 2
    for control_file do
        case $control_file in
            "$work"/*) [ -r "${control_file%%#*}" ] || proof_die "missing ${control_file##*/}" ;;
        esac
    done
    proof_reader "$control_reader"
    { : >"$control_reply" && : >"$work/reason"; } || exit 1
    control_code=0
    "$reader" "$@" >"$control_reply" 2>"$work/reason" || control_code=$?
    if [ "$control_code" = 0 ] && [ -s "$control_reply" ]; then return 0; fi
    cat "$work/reason" >&2 || exit 1
    case $control_reader:$control_code in
        json_packets:*) exit 1 ;;
        *:0) proof_die "$control_reader gave no answer" ;;
        *:1) [ -s "$work/reason" ] || echo 'invalid Core inputs' >&2 ;;
        *) proof_die "$control_reader ended with status $control_code" ;;
    esac
    exit "${refusal_status:-1}"
}

# refuses PACKAGE ARGUMENT... succeeds when a reader rejects its input.
refuses() {
    control proof_call "$work/refused" "$@"
    [ "$accepted" = false ]
}

# same_file FIRST SECOND compares two files. Only a difference is false.
same_file() {
    same_file_status=0
    cmp -s "$1" "$2" || same_file_status=$?
    [ "$same_file_status" -le 1 ] || proof_die 'comparison failed'
    return "$same_file_status"
}

# split_reply HEADER BODY FIRST SECOND: the first number of HEADER is the
# length of the first part of BODY. Neither part may be empty.
split_reply() {
    split_at=$(proof_json "$1" /0) || return 1
    split_size=$(wc -c <"$2") || return 1
    [ "$split_at" -gt 0 ] && [ "$split_at" -lt "$split_size" ] || return 1
    head -c "$split_at" "$2" >"$3" || return 1
    tail -c "+$((split_at+1))" "$2" >"$4"
}

# Clang, the object, the runtime and the driver must give the recorded
# program. boot_link PACKET OBJECT GMP CLANG NAME DRIVER INPUT OUTPUT
# leaves the program digest in `linked`.
boot_library() {
    mkdir "$2" || exit 1
    sh "$here/sail_library/stage.sh" "$1/inputs/releases/sail-0.19.tbz" "$2/release" >/dev/null ||
        proof_die 'different bytes for sail-0.19.tbz or staging failure'
    listed '.runtime|to_entries[]|"\(.value) \(.key)"' "$(joint_profile policy)" >"$2/runtime"
    while read -r expect part; do
        if [ "$part" = sail.c ]; then expect=$(joint_pin combined originalRuntime) || exit 1; fi
        take "$2/release/$part" "$2/$part" 2097152 "$expect"
    done <"$2/runtime" || exit 1
    rm -rf "$2/release" || exit 1
}
# compiler_path FILE prints the full path of a compiler. The link runs in
# another folder. A bare name is a file of this folder, never of PATH.
compiler_path() {
    [ -f "$1" ] || proof_die 'missing compiler'
    compiler_folder=$(CDPATH='' cd -- "$(dirname -- "$1")" && pwd -P) || exit 1
    printf '%s/%s\n' "$compiler_folder" "${1##*/}"
}
boot_link() {
    boot=$(mktemp -d "$work/tmp/boot.XXXXXX") || exit 1
    same "$(archive_answer digest "$2")" "$(proof_value "$effect_plan" /object)" || proof_die 'wrong Arm object'
    boot_object=$(CDPATH='' cd -- "$(dirname "$2")" && pwd -P) || exit 1
    boot_object=$boot_object/${2##*/}
    boot_clang=$(compiler_path "$4") || exit 1
    boot_library "$1" "$boot/lib"
    boot_gmp=$(CDPATH='' cd -- "$3" && pwd -P) || exit 1
    if [ "${9:-}" = repaired ]; then
        proof_call "$boot/sail.c" a32_runtime repair "$boot/lib/sail.c"
        mv "$boot/sail.c" "$boot/lib/sail.c" || exit 1
    fi
    cp "$6" "$boot/lib/$5.c" || exit 1
    (cd "$boot/lib" && "$boot_clang" -Wl,-reproducible -O0 -DHAVE_SETCONFIG -I "$boot_gmp/include" "$5.c" \
        elf.c rts.c sail.c sail_failure.c sail_config.c cJSON.c "$boot_object" \
        -L "$boot_gmp/lib" -lgmp -lz -o "$boot/lib/$5") >&2 || proof_die 'trial link failed'
    feed "$7" "$boot/lib" 120 "./$5" >"$8" 2>"$boot/errors" || proof_die 'native trial failed'
    [ ! -s "$boot/errors" ] || proof_die 'unexpected native diagnostics'
    linked=$(archive_answer digest "$boot/lib/$5") || exit 1
    rm -rf "$boot" || exit 1
}

# trial_harness STAGE MODEL ROWS OUTPUT writes the driver that runs every
# vector, predicate, remaining or search trial.
trial_harness() {
    case $1 in
    vector) set -- full-harness VECTOR "$2" "$3" "$4" ;;
    remaining) set -- vector-harness VECTOR "$2" "$3" "$4" ;;
    *) set -- harness BODY "$2" "$3" "$4" ;;
    esac
    model_layout "$3" "$5.abi"
    proof_call "$5.source" predicate_trials "$1" "$4" "$3" "$5.abi" "$here/count_trials/ABI.c.in" \
        "$here/count_trials/PRE.c.in" "$here/predicate_trials/$2.c.in" "$here/count_trials/TRAPS.c.in"
    rm "$5.abi" || exit 1
    mv "$5.source" "$5" || exit 1
}

# The declarations of the observed state with the layouts of the model.
model_layout() { proof_call "$2" step_control abi "$1"; }

# trial_records STAGE ROWS FOLDER writes the requests, the independently
# predicted answers and the labels to inputs, expected and labels.
trial_records() {
    case $1 in
    vector) set -- vector "$2" "$3" 27540 1152 256 ;;
    predicate) set -- cases "$2" "$3" 7440 1248 40 ;;
    search) set -- search "$2" "$3" 5120 1248 40 ;;
    remaining) set -- remaining "$2" "$3" 4800 1152 256 ;;
    esac
    proof_call "$3/records" predicate_trials "$1" "$2"
    parts "$3/records" "$3/labels" "$3/body"
    [ "$(($(wc -c <"$3/body")))" = "$(($4*($5+$6)))" ] || proof_die 'trial framing'
    [ "$1" = search ] || [ "$(archive_answer count "$3/labels")" = "$4" ] || proof_die 'trial count'
    head -c "$(($4*$5))" "$3/body" >"$3/inputs" || exit 1
    tail -c "+$(($4*$5+1))" "$3/body" >"$3/expected" || exit 1
    rm "$3/records" "$3/body" || exit 1
}

# runtime_facts PACKET FOLDER writes FOLDER/runtime, the checked facts of
# the Sail runtime that the operand proofs use.
runtime_facts() {
    mkdir "$2/lib" || exit 1
    sh "$here/sail_library/stage.sh" "$1/inputs/releases/sail-0.19.tbz" "$2/lib/release" >/dev/null ||
        proof_die 'different bytes for sail-0.19.tbz or staging failure'
    if [ ! -s "$2/names.json" ]; then arm_sources "$1" "$2"; fi
    proof_call "$2/runtime" operand_atoms runtime "$2/lib/release/sail.c" "$2/lib/release/sail.h" \
        "$(source_file src/prelude.sail "$2")"
    rm -rf "$2/lib" || exit 1
}

# a32_cases MODE ROWS FOLDER writes the requests for the linked program to
# inputs, the answers, the counts to metadata and one label for each case.
a32_cases() {
    proof_call "$3/cases" a32_trials "$1" "$2"
    parts "$3/cases" "$3/header" "$3/body"
    proof_json "$3/header" /0 >"$3/metadata" || exit 1
    proof_json "$3/header" /1 >"$3/labels" || exit 1
    a32_size=$(archive_answer count "$3/labels") || exit 1
    a32_size=$((108*a32_size))
    [ "$a32_size" -lt "$(wc -c <"$3/body")" ] || proof_die 'incomplete A32 request or answer stream'
    head -c "$a32_size" "$3/body" >"$3/inputs" || exit 1
    tail -c "+$((a32_size+1))" "$3/body" >"$3/answers" || exit 1
}

# model_bodies OUTPUT NAMES SPANS MODEL reads generated functions. NAMES and
# the members of OUTPUT leave out the leading z.
model_bodies() {
    jq -c 'map("z"+.)' "$2" >"$1.names" || exit 1
    proof_call "$1.bodies" joint_build bodies "$1.names" "$3" "$4"
    proof_call "$1.texts" json_packets column "$1.names" "$1.bodies"
    proof_call "$1.lines" json_packets lines "$1.texts"
    effect_named "$2" "$1.lines" "$1"
    rm "$1.names" "$1.bodies" "$1.texts" "$1.lines" || exit 1
}

# helper_tree OUTPUT NAME TEXT true|false [MODE]
# Parse one definition. OUTPUT is [name, parameters, body, target], where a
# generated function with a result pointer names it as the target.
helper_tree() {
    if [ "$4" = true ]; then
        printf 'z%s' "$2" >"$1.key" || exit 1
        proof_call "$1.reply" helper_syntax "$1.key" "$3"
        jq -c '.[0] as $type|.[1]|if $type!="void" then [map(.[1]),null]
            elif (.[0][0]//"")|endswith("*") then [(.[1:]|map(.[1])),.[0][1]]
            else null end' "$1.reply" >"$1.pointer" || exit 1
        helper_pointer=$(cat "$1.pointer") || exit 1
        [ "$helper_pointer" != null ] || refuse 'missing result pointer'
        json "$1" "[\"$2\",\$1/0,\$2/2,\$1/1]" "$1.pointer" "$1.reply"
        rm "$1.pointer" || exit 1
    else
        printf '%s' "${5:-:helper-s}" >"$1.key" || exit 1
        proof_call "$1.reply" helper_syntax "$1.key" "$3"
        helper_name_read=$(proof_value "$1.reply" /0) || exit 1
        [ "$helper_name_read" = "$2" ] || refuse "wrong source $2"
        json "$1" '[$1/0,$1/1,$1/2,null]' "$1.reply"
    fi
    rm "$1.key" "$1.reply" || exit 1
}

# helper_program OUTPUT NAMES BODIES true|false [PREPARE]
# PREPARE is a mode of reply_tables that adapts the texts beforehand.
helper_program() {
    helpers=$(mktemp -d "$work/tmp/helpers.XXXXXX") || exit 1
    helper_output=$1
    helper_names=$2
    helper_compiled=$4
    if [ -n "${5:-}" ]; then
        jq -c --argjson compiled "$4" --slurpfile bodies "$3" 'map([.,$bodies[0][.],$compiled])' \
            "$2" >"$helpers/request" || exit 1
        [ -s "$helpers/request" ] || proof_die 'missing helper bodies'
        proof_call "$helpers/texts" reply_tables "$5" "$helpers/request"
    else proof_call "$helpers/texts" json_packets column "$2" "$3"
    fi
    mkdir "$helpers/text" "$helpers/tree" || exit 1
    proof_call "$helpers/list" json_packets texts "$helpers/texts" "$helpers/text"
    set -- "$helpers"/text/*
    helper_list=$(listed '.[]' "$helper_names") || exit 1
    for helper_name in $helper_list; do
        helper_tree "$helpers/tree/${1##*/}" "$helper_name" "$1" "$helper_compiled"
        shift
    done
    archive_answer array "$helpers"/tree/* >"$helper_output" || exit 1
    rm -rf "$helpers" || exit 1
}

# paired_helpers OUTPUT MODE SAIL C NAMES C_NAMES evaluates the source and
# the generated definitions side by side.
paired_helpers() {
    helper_program "$1.source" "$5" "$3" false
    helper_program "$1.generated" "$6" "$4" true
    json "$1.request" '[$1,$2]' "$1.source" "$1.generated"
    proof_call "$1" reply_tables "$2" "$1.request"
    rm "$1.source" "$1.generated" "$1.request" || exit 1
}

# decoder_clauses DIR reads the clauses of all groups to DIR/dispatch, an
# array of rows, misses and root routes.
decoder_clauses() { proof_call "$1/dispatch" dispatch_clauses read "$1/names.json" "$1"/arm/*; }

# decoder_unit OUTPUT GROUP SPANS MODEL reads one generated decoder with
# its fields in source form. OUTPUT is [rows, miss].
decoder_unit() {
    printf '["z__Decode%s"]\n' "$2" >"$1.name" || exit 1
    proof_call "$1.body" joint_build bodies "$1.name" "$3" "$4"
    proof_call "$1.text" json_packets text "$1.body" "/z__Decode$2"
    proof_call "$1.reply" dispatch_decode unit "$2" "$1.text"
    decoder_miss=$(proof_json "$1.reply" /1) || exit 1
    if [ "$decoder_miss" = null ]; then decoder_part='.[0]'; else decoder_part='.need,.avoid,.fields'; fi
    jq -c "[.[0][]|$decoder_part]" "$1.reply" >"$1.fields" || exit 1
    proof_call "$1.converted" dispatch_tables convert "$1.fields"
    jq -c --slurpfile f "$1.converted" 'if .[1]==null then
            [[.[0]|to_entries[]|[$f[0][.key],.value[1]]],null]
        else [[.[0]|to_entries[]|.value+{need:$f[0][3*.key],avoid:$f[0][3*.key+1],fields:$f[0][3*.key+2]}],.[1]]
        end' "$1.reply" >"$1" || exit 1
    rm "$1.name" "$1.body" "$1.text" "$1.reply" "$1.fields" "$1.converted" || exit 1
}
