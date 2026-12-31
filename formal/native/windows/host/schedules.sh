# Generate the write and diagnostic schedule proofs. The Makoto generator
# supplies ordered batches of source modules and their expected theorems.
# Loaded after common.sh, receipt.sh and entries.sh.
# shellcheck shell=sh disable=SC2016,SC2034,SC2154

# schedule OUTPUT MODE FIELDS [JQ OPTION...] keeps the order of members,
# which fixes the order of the generated batches.
schedule() (
    output=$1 mode=$2 fields=$3
    shift 3
    jq -acjn --arg mode "$mode" "$@" "{mode:\$mode}+($fields)" >"$output.request"
    check "$output" write_sources "$output.request"
    rm -f "$output.request" "$output.log"
)
# own_source ROW tells whether a [module, source, expected] row supplies its
# source. A null source names a module of this checkout.
own_source() {
    holds "$1" 'if type=="array" and length==3 and (.[1]|type=="null" or type=="string") then .[1]!=null
        else error("not a proof row") end'
}
# check_source DIRECTORY MODULE EXPECTED [MESSAGE] compares complete bytes.
check_source() {
    source_label=${4:-unexpected generated proof source for $2}
    present "$1/$2.lean"
    if ! attempt "$work/same" comparison source "$1/$2.lean" "$3" || [ "$(cat "$work/same")" != ok ]; then
        if ! $brief && [ -f "$work/same.log" ]; then cat "$work/same.log" >&2; fi
        die "$source_label"
    fi
}
# check_sources DIRECTORY JOBS [every] compares each row that has its own
# source. The archive reader has already compared the modules of this
# checkout. With `every`, a row without a source is a refusal.
check_sources() {
    while IFS= read -r row <&5; do
        printf '%s' "$row" >"$work/row"
        if own_source "$work/row"; then
            source_module=$(jq -r '.[0]' "$work/row")
            case $source_module in ''|*[!A-Za-z0-9_]*) die "invalid proof module $source_module" ;; esac
            jq -j '.[1]' "$work/row" >"$work/expected"
            check_source "$1" "$source_module" "$work/expected"
        elif [ "${3:-}" = every ]; then
            die "missing generated proof source for $(jq -r '.[0]' "$work/row")"
        fi
    done 5<"$2"
}
# object OUTPUT ROWS joins one-member objects in order.
object() { jq -acjs 'add // {}' "$2" >"$1"; }
model_kind() { if [ "$1" = writes ]; then echo writer; else echo reader; fi; }

# schedule_images OUTPUT PLAN IMAGES collects the images a plan starts from.
schedule_images() (
    : >"$1.rows"
    jq -r '.inputs[]' "$2" >"$1.names"
    while IFS= read -r name; do
        hex "$3/$name.exe" >"$1.image"
        jq -acn --arg name "$name" --rawfile image "$1.image" '{($name):$image}' >>"$1.rows"
    done <"$1.names"
    object "$1" "$1.rows"
)

# schedule_controls OUTPUT ARCH IMAGES GRAPHS writes the waves that check
# the normal, failing and combined read schedules.
schedule_controls() (
    output=$1 arch=$2 images=$3 graphs=$4
    scratch=$(mktemp -d "$work/controls.XXXXXXXX")
    encode . "$graphs" >"$scratch/graphs"
    check "$scratch/ok" comparison graphs "$scratch/graphs"
    : >"$scratch/parsed.rows"
    for name in octet pair; do
        parse_image "$scratch/layout" "$arch" "$images/$name.exe"
        parsed_image "$scratch/parsed" "$arch" "$scratch/layout"
        jq -acn --arg name "$name" --rawfile parsed "$scratch/parsed" '{($name):$parsed}' >>"$scratch/parsed.rows"
    done
    object "$scratch/parsed.all" "$scratch/parsed.rows"
    schedule "$scratch/requests" requests '{arch:$arch,parsed:$parsed[0],graphs:$graphs[0]}' \
        --arg arch "$arch" --slurpfile parsed "$scratch/parsed.all" --slurpfile graphs "$graphs"
    jq -ac 'to_entries[]' "$scratch/requests" >"$scratch/rows"
    : >"$scratch/sources"
    while IFS= read -r row; do
        printf '%s' "$row" | encode .value >"$scratch/request"
        kind=$(jq -r '.kind // ""' "$scratch/request")
        encoded=true
        case $kind in
            '') check "$scratch/source" pair_sources "$scratch/request"
                if holds "$scratch/request" '.task!="coverage"'; then encoded=false; fi ;;
            Octet) cp "$win/comparison/Octet.lean.in" "$scratch/source" ;;
            *[!A-Za-z]*) die "invalid schedule kind $kind" ;;
            *) check "$scratch/source" comparison render "$scratch/request" "$win/comparison/$kind.lean.in" ;;
        esac
        printf '%s' "$row" | jq -ac --argjson encoded "$encoded" --rawfile source "$scratch/source" \
            '{(.key):(if $encoded then $source else ($source|fromjson) end)}' >>"$scratch/sources"
    done <"$scratch/rows"
    object "$scratch/all" "$scratch/sources"
    schedule "$output" waves '{sources:$sources[0]}' --slurpfile sources "$scratch/all"
    rm -rf "$scratch"
)
