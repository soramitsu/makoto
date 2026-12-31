# shellcheck shell=bash disable=SC2154,SC2034
# Steps shared by core_closed.sh and fixture_trace.sh. The caller supplies
# native and work, and has sourced release/literal_tools.sh. Functions
# return a status because errexit is off wherever a caller tests one.

# closed_start IMAGE CORE: freeze the inputs and find the observers.
closed_start() {
    cases=$native/closed_fixtures/cases.json
    reader=${MAKOTO_IMAGE_READER:-$(literal_build image)}
    fixtures=${MAKOTO_CLOSED_FIXTURES:-$(literal_build closed_fixtures)}
    mkdir "$work/given"
    cp -- "$1" "$work/given/image"
    cp -- "$2" "$work/core"
    closed_open "$work/given"
}

# closed_open FOLDER: read the tables of one image.
closed_open() {
    "$reader" index "$1/image" >"$1/index" || return 1
    "$reader" ranges "$1/image" "$work/core" >"$1/ranges" || return 1
}

# checked OUTPUT COMMAND...: a checker accepts by printing its result and
# refuses with status 1. Any other end is a failure of the checker.
checked() {
    local output=$1 status=0
    shift
    "$@" >"$output" 2>"$work/refusal" || status=$?
    if [ "$status" = 0 ] && [ -s "$output" ]; then return 0; fi
    if [ -s "$work/refusal" ]; then cat "$work/refusal" >&2; else echo 'invalid Core inputs' >&2; fi
    if [ "$status" -gt 1 ]; then return 2; fi
    return 1
}

# The formatter's cache helper extends the ordinary call.
closed_cache() {
    if [ -z "${cache:-}" ]; then
        local machine=${MAKOTO_LITERAL_MACHINE:-}
        if [ -z "$machine" ]; then machine=$(literal_build release/literal_machine) || return 1; fi
        jq -c '.fns|map(.name)' "$work/core" >"$work/helpers" || return 1
        checked "$work/helper" "$machine" symbol "$work/helpers" || return 1
        cache=$(cat "$work/helper") || return 1
    fi
}

# closed_run FOLDER MODE MODEL AVAILABLE ARGUMENT...: a report is never
# empty, so an observer that prints nothing has failed.
closed_run() {
    local folder=$1 mode=$2 model=$3 available=$4
    shift 4
    "$fixtures" "$mode" "$model" "$work/core" "$folder/image" "$folder/ranges" "$folder/index" "$available" "$@" \
        >"$work/run" || return $?
    [ -s "$work/run" ] || { echo 'empty closed fixture report' >&2; return 2; }
    cat "$work/run"
}

# closed_id MODULE NAME: the number of a Core function.
closed_id() {
    jq -er --arg module "$1" --arg name "$2" '
        [.fns|to_entries[]|select(.value.name == {$module,$name})|.key] |
        if length == 1 then .[0] else error("missing or ambiguous function") end' "$work/core"
}

# Lean refuses with status 1, so another failure needs another status.
closed_compile() (
    cd "$formal" || exit 2
    export LEAN_PATH="$3"
    lean -DwarningAsError=true -R "$1" -o "$2/$4.olean" "$1/$4.lean"
)

# closed_units FOLDER OUT MODEL AVAILABLE NAMES: write and check the return
# theorems of closed fixtures. Status 3 is a refusal by the observer and
# status 4 a statement that Lean does not prove. Rows go to work/rows.
closed_units() {
    local status=0 out
    mkdir -p -- "$2" || return 1
    out=$(cd -- "$2" && pwd -P) || return 1
    closed_run "$1" units "$3" "$4" "$5" >"$work/units" || return $?
    jq -j .source "$work/units" >"$out/ClosedNativeCandidate.lean" || return 1
    jq -c .rows "$work/units" >"$work/rows" || return 1
    closed_compile "$out" "$out" "$out" ClosedNativeCandidate || status=$?
    if [ "$status" = 1 ]; then return 4; fi
    [ "$status" = 0 ] || return 1
    ( cd "$formal" && LEAN_PATH=$out leanchecker ClosedNativeCandidate ) || return 1
}

text_checkers() {
    loans=${MAKOTO_TEXT_LOANS:-${loans:-}}
    objects=${MAKOTO_TEXT_OBJECT:-${objects:-}}
    if [ -z "$loans" ]; then loans=$(literal_build release/text_loans) || return 2; fi
    if [ -z "$objects" ]; then objects=$(literal_build text_object) || return 2; fi
}

# closed_address KEY MODE: the target of a linked reference in the prologue.
closed_address() {
    jq -ce ".$1" "$work/packets" >"$work/packet" || return 2
    checked "$work/address" "$objects" "$2" "$work/packet" || return $?
    jq -e 'select(type == "number")' "$work/address" || return 2
}

# text_stack FOLDER ID checked|release PLAN [closed]: bind the imports of
# a large-frame prologue and check its actual instructions. Status 1 is a
# refusal of these instructions.
text_stack() {
    local folder=$1 id=$2 kind=$3 plan=$4 mode=--prefix slot guard copy failure fixed
    text_checkers || return 2
    checked "$work/linkage" "$reader" linkage "$folder/image" || return 2
    closed_run "$folder" packets package - "$id" >"$work/packets" || return $?
    slot=$(closed_address slot got) || return $?
    guard=$(closed_address guard got) || return $?
    fixed=$(jq -r '.fixed // ""' "$work/packets") || return 2
    if [ -n "$fixed" ]; then echo "$fixed" >&2; return 1; fi
    copy=$(closed_address copy call) || return $?
    printf '{"slot":%s,"guard":%s,"copy":%s}' "$slot" "$guard" "$copy" >"$work/found" || return 2
    closed_run "$folder" stack package - "$id" "$work/linkage" "$work/found" "$kind" >"$work/stack" || return $?
    if [ "${5:-}" = closed ]; then
        failure=$(closed_address failure call) || return $?
        printf '{"slot":%s,"guard":%s,"copy":%s,"failure":%s}' "$slot" "$guard" "$copy" "$failure" >"$work/found" || return 2
        closed_run "$folder" stack package - "$id" "$work/linkage" "$work/found" "$kind" >"$work/stack" || return $?
        mode=--closed
    fi
    echo "[$id]" >"$work/chosen" || return 2
    closed_run "$folder" code package - "$work/chosen" >"$work/instructions" || return 2
    checked "$plan" "$loans" "$mode" "$work/stack" "$work/instructions" "$release/text_loans/initial.lean.inc"
}

# loan_controls literals|plan: every edited image must lose its proof.
# The full plan also changes the evidence of the function inventory.
loan_controls() {
    local mode=$1 count=0 index id text label paths status malformed changed=$work/edited
    local controls=${MAKOTO_IMAGE_CONTROLS:-}
    if [ -z "$controls" ]; then controls=$(literal_build image_controls) || return 1; fi
    closed_cache || return 1
    jq -cS --slurpfile ranges "$work/given/ranges" '{fns:(.fns|map(.name)),entries:$ranges[0]}' \
        "$work/core" >"$work/metadata" || return 1
    if [ "$mode" = plan ]; then
        identity_controls "$controls" || return 1
        count=$changes
    fi
    checked "$work/edits" "$controls" "$mode" "$work/metadata" || return 1
    jq -ce .available "$work/edits" >"$work/lent" || return 1
    jq -er '.edits[]|[.index,.id,.text,.label]|@tsv' "$work/edits" >"$work/edit-rows" || return 1
    mkdir -p "$changed" || return 1
    while IFS='	' read -r index id text label; do
        checked "$changed/image" "$controls" edit "$work/metadata" "$work/given/image" "$index" || return 1
        closed_open "$changed" || return 1
        if [ "$text" = true ]; then
            status=0
            text_stack "$changed" "$id" checked "$work/changed-plan" 2>"$work/verdict" || status=$?
            if [ "$status" = 0 ]; then echo "accepted $label" >&2; return 1; fi
            malformed=0
            grep -q '^invalid closed fixture observation$' "$work/verdict" || malformed=$?
            if [ "$status" != 1 ] || [ "$malformed" != 1 ]; then
                cat "$work/verdict" >&2
                return 1
            fi
        else
            paths=$(closed_run "$changed" returns "$cache" "$work/lent" "$id") || return 1
            if [ "$paths" != 0 ]; then echo "accepted $label" >&2; return 1; fi
        fi
        count=$((count+1))
    done <"$work/edit-rows"
    refused=$count
}

# identity_controls CONTROLS: the inventory accepts the unchanged rows, its
# call graph keeps every direct call, and each altered identity is refused.
identity_controls() {
    local controls=$1 total i key status inventory=${MAKOTO_INVENTORY:-}
    if [ -z "$inventory" ]; then inventory=$(literal_build inventory) || return 1; fi
    checked "$work/identities" "$controls" identities "$work/metadata" "$work/given/image" || return 1
    jq -c --slurpfile core "$work/core" --slurpfile index "$work/given/index" --slurpfile ranges "$work/given/ranges" '
        def packet: {functions:$index[0].functions,bound:($ranges[0]|map(.[0:2])),
            fns:($core[0].fns|map(if .intrinsic == null then .name else null end)),
            labels:keys_unsorted,groups:[.[]]};
        [null,(.[0]|packet)],(.[1:][]|[.[0],(.[1]|packet)])' "$work/identities" >"$work/packets" || return 1
    total=$(wc -l <"$work/packets") || return 1
    changes=0
    for ((i=1; i<=total; i++)); do
        sed -n "${i}p" "$work/packets" >"$work/row" || return 1
        jq -c '.[1]' "$work/row" >"$work/packet" || return 1
        if [ "$i" = 1 ]; then
            checked "$work/linked" "$inventory" linked "$work/packet" "$work/given/image" || return 1
            jq -c '.[1]' "$work/linked" >"$work/calls" || return 1
            checked "$work/kept" "$controls" calls "$work/calls" || return 1
            continue
        fi
        key=$(jq -r '.[0]' "$work/row") || return 1
        status=0
        checked "$work/linked" "$inventory" linked "$work/packet" "$work/given/image" 2>"$work/verdict" || status=$?
        if [ "$status" = 0 ]; then echo "proof identity accepted altered $key" >&2; return 1; fi
        if [ "$status" != 1 ]; then cat "$work/verdict" >&2; return 1; fi
        case "$(cat "$work/verdict")" in
            'invalid proof identity or dependency'|'circular or ungrounded proof dependencies') ;;
            *) cat "$work/verdict" >&2; return 1 ;;
        esac
        changes=$((changes+1))
    done
}
