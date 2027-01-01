# Generate the entry theorems for the linked images. Proof production and
# archive comparison use the same functions.
# Loaded after common.sh and receipt.sh.
# shellcheck shell=sh disable=SC2016,SC2034,SC2154
model='Windows Arm64 X86 Raw PE Prefix Entries'
read_model='Packed FieldRules Symbolic Blocks PairStreams ReadSchedules ReadExecution'
read_cases='PairAfterByte PairAfterEof PairAfterHandle PairAfterPipe PairFirstError OctetReads'
prelude='open Windows
set_option maxRecDepth 100000
set_option maxHeartbeats 80000000
'
block_size=8
pair_count=65793
pair_inputs='["","00","ff","0000","ff00","00ff","ffff","1122","807f","112233"]'
read_error=726561645f627974653a20737464696e2072656164206661696c65640a
alloc_error=736372617463685f627974657320616c6c6f636174696f6e206661696c65640a

title() { printf '%s\n' "$1" | awk '{print toupper(substr($0,1,1)) tolower(substr($0,2))}'; }

# entry_source OUTPUT MODE FIELDS [JQ OPTION...]
entry_source() (
    output=$1 mode=$2 fields=$3
    shift 3
    encode -n --arg mode "$mode" --arg prelude "$prelude" --argjson pairs "$pair_inputs" "$@" \
        "{mode:\$mode,prelude:\$prelude}+($fields)" >"$output.request"
    set -- "$output" entry_sources "$output.request"
    case $mode in
        proof) template=PairSuffix ;; outputs) template=OutputCases ;;
        stream) template=Stream ;; reader) template=ReaderInput ;; *) template='' ;;
    esac
    if [ -n "$template" ]; then set -- "$@" "$win/entry_sources/$template.lean.in"; fi
    check "$@"
    rm -f "$output.request" "$output.log"
)
byte_block() { entry_source "$1" block '{start:$start,size:$size}' --argjson start "$2" --argjson size "$block_size"; }
stream_proof() { entry_source "$1" stream '{size:$size}' --argjson size "$block_size"; }

parse_image() { check "$1" pe_reader "$2" "$3"; }
# parsed_image OUTPUT ARCH LAYOUT
parsed_image() {
    jq -e --arg arch "$2" '.arch==$arch' "$3" >/dev/null || die 'wrong proposed PE architecture'
    encode . "$3" >"$1.request"
    check "$1" pe_cases "$1.request"
}

# entry_proof OUTPUT ARCH IMAGE NAME STDOUT STATUS MUTATIONS renders the
# theorems for one release. OUTPUT.scenarios holds their execution schedules.
entry_proof() (
    output=$1 arch=$2 image=$3 name=$4 stdout=$5 status=$6 mutations=$7
    parse_image "$output.layout" "$arch" "$image"
    hex "$image" >"$output.image"
    hex "$stdout" >"$output.stdout"
    set -- --arg arch "$arch" --arg name "$name" --argjson status "$status" \
        --rawfile image "$output.image" --rawfile output "$output.stdout"
    entry_source "$output.scenarios" cases \
        '{name:$name,output:$output,status:$status,pairs:$pairs,read:$read,alloc:$alloc}' \
        "$@" --arg read "$read_error" --arg alloc "$alloc_error"
    entry_source "$output.proof" proof '{arch:$arch,image:$image,name:$name,scenarios:$scenarios[0]}' \
        "$@" --slurpfile scenarios "$output.scenarios"
    : >"$output.head"
    : >"$output.tail"
    case $name in pair|octet)
        echo 'import Lean' >"$output.head"
        parsed_image "$output.tail" "$arch" "$output.layout" ;;
    esac
    if $mutations && [ "$name" = transfer ]; then
        entry_source "$output.tail" controls '{arch:$arch,image:$image,layout:$layout[0],output:$output,status:$status}' \
            "$@" --slurpfile layout "$output.layout"
    fi
    cat "$output.head" "$output.proof" "$output.tail" >"$output"
)

# output_controls OUTPUT ARCH IMAGES ENTRIES covers every output prefix and
# uniform chunk cap in all seven writers.
output_controls() (
    output=$1 arch=$2 images=$3 entries=$4
    : >"$output.rows"
    for name in $fixtures; do
        hex "$images/$name.exe" >"$output.image"
        jq -c --arg name "$name" --rawfile image "$output.image" \
            '.[$name].stdout_hex|select(.!="")|[$name,$image,.]' "$entries" >>"$output.rows"
    done
    entry_source "$output" outputs '{arch:$arch,outputs:$rows}' --arg arch "$arch" --slurpfile rows "$output.rows"
)

# check_model REPORT and check_image REPORT ARCH NAME IMAGE entry|writer
check_model() { check "$work/model.$$" refinement model "$1" "$win"; }
check_image() { check "$work/image.$$" refinement "$5" "$2" "$3" "$1" "$4"; }

# Require the complete transport layout before reading any member of it.
check_inventory() {
    if [ "$2" = true ]; then set -- "$1" local; else set -- "$1" signed; fi
    check "$work/inventory.$$" refinement "$2" "$1"
}
# check_producer OUTPUT DIRECTORY ARCH writes the origin of an export.
check_producer() {
    check_inventory "$2" "$has_unsigned"
    producer "$1" "$2" "$3"
}
