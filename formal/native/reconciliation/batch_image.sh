#!/usr/bin/env bash
# Read the linked record_batch, its Rust callers and their stack frames.
# Every answer comes from the native image, closure and adapter readers.
# The image is data. Each mode reads one private copy and never runs it.
set -euo pipefail
# This script uses <( ), which bash 3.2 refuses in POSIX mode. So errexit
# is off inside $( ), and every step of such a function returns its failure.
# shellcheck source=reservation_host.sh
source "$(dirname "$0")/reservation_host.sh"
usage() {
    cat <<'TEXT'
usage: batch_image.sh MODE IMAGE [ARGUMENT]
  body [SYMBOL]     raw instructions of the batch, or of SYMBOL or *SUFFIX
  entry [SYMBOL]    decimal address of the same function
  code SYMBOL...    [address,"hex"] rows of several functions, from one copy
  text              raw bytes of the instruction section
  frame             stack bytes of the batch, including a grouped fallback
  grouped-frame FILE  the same for a grouped batch whose bytes equal FILE
  relink REBUILD    compare every backed section with a second link
  adapter           guard, call and descriptors of the Rust batch wrapper
  adapter-controls  rejected bit and binding changes of that wrapper
  calls             site and row range of the sixteen timed calls
  lift              Lean source and report for the timed closure
  lift-controls     the same with every rejected instruction change
Set MACHO_IMAGE, TIMED_CLOSURE and BATCH_ADAPTER to use built readers.
TEXT
}
invalid() { usage >&2; exit 2; }
case ${1:-} in -h|--help) usage; exit 0 ;; esac
(( $# >= 2 )) && [[ $2 ]] || invalid
mode=$1 file=$2 extra=${3:-}
[[ $mode == code ]] || (( $# <= 3 )) || invalid
case $mode in
    body|entry) ;;
    grouped-frame|relink|code) [[ $extra ]] || invalid ;;
    frame|text|adapter|adapter-controls|calls|lift|lift-controls) (( $# == 2 )) || invalid ;;
    *) invalid ;;
esac
batch=_makoto_23niue_fee_reconciliation_14reconciliation_record_batch
wrapper='*_4main6corpus3ffi12record_batch'
reservation_init
# Bash 3.2 leaves an EXIT trap with status 0 after a failed ${name:?}.
# Only a run that reaches its end may report success.
finished=
trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
# build_reader prints the path even after a failed build.
built() {
    local path
    path=$(build_reader "$1") || return 1
    [[ -x $path ]] || return 1
    echo "$path"
}
image=${MACHO_IMAGE:-$(built image)}
if [[ $mode != relink ]]; then
    closure=${TIMED_CLOSURE:-$(built timed_closure)}
    "$closure" caller-file "$file" >"$work/image"
    # The image reader has its own refusal for an empty file.
    [[ ! -s $file ]] || answered "$work/image"
fi

# Name the symbol behind a generic refusal of a readable image. Count the
# names that equal the text, end with *SUFFIX, or contain =PART.
explain() {
    local name text first last
    if ! "$image" index "$work/image" >"$work/symbols" 2>"$work/unread"; then
        cat "$work/unread" >&2
        return 1
    fi
    # Each symbol row starts with the file range of its name.
    read -r first last < <(sed 's/.*"symbols":\[//; s/\],"functions".*//' "$work/symbols" |
        tr -d '[' | tr ']' '\n' | sed 's/^,//' |
        awk -F , 'NF>=2 { if (!n++ || $1<a) a=$1; if ($2>b) b=$2 } END { print a+0,b+0 }')
    : >"$work/strings"
    # An image without symbols has no names. macOS head refuses length 0.
    if [[ $last != 0 ]]; then
        head -c "$last" "$work/image" | tail -c "$((last-first))" | tr '\0' '\n' >"$work/strings"
    fi
    for name in "$@"; do
        case $name in
            '*'*) text="ambiguous or absent timing symbol ${name#\*}" ;;
            =*) text='ambiguous assertion handler' ;;
            *) text="missing or ambiguous symbol $name" ;;
        esac
        if [[ $(LC_ALL=C awk -v want="$name" '
            BEGIN { kind=substr(want,1,1); if (kind=="*" || kind=="=") want=substr(want,2) }
            kind=="*" { n+=length($0)>=length(want) && substr($0,length($0)-length(want)+1)==want; next }
            kind=="=" { n+=index($0,want)>0; next }
            $0==want { n++ }
            END { print n+0 }' "$work/strings") != 1 ]]; then
            echo "$text" >&2
            return 1
        fi
    done
    echo 'ambiguous or patched function entry' >&2
    return 1
}
# Write the entry and the instructions of each selected function. The
# reader refuses an alias, a misaligned entry and a patched instruction.
select_code() {
    local names='' name
    for name in "$@"; do
        [[ $name != *[\"\\]* && $name != *[[:cntrl:]]* ]] || { echo 'invalid symbol name' >&2; return 1; }
        names=$names${names:+,}\"$name\"
    done
    printf '[%s]' "$names" >"$work/names" || return 1
    reply "$image" code "$work/image" "$work/names" >"$work/code" || return 1
    tr -d '[]"' <"$work/code" | tr , '\n' | paste -d ' ' - - >"$work/functions"
}
# Print the entry of function $1. Save its bytes, unframed, in file $2.
function_bytes() {
    local entry data
    read -r entry data < <(sed -n "$1p" "$work/functions") || return 1
    [[ $entry && $data ]] || return 1
    printf '[[%s,%s]]' "$entry" "$(( ${#data} / 2 ))" >"$work/span" || return 1
    reply "$image" text "$work/image" "$work/span" >"$2" || return 1
    echo "$entry"
}
# The body of frame comes from the text of the image. Compare it with the
# instructions that the function lookup returns.
grouped() {
    local entry data target held
    select_code "$batch" _mk_fn7 || return 1
    read -r entry data < <(sed -n 1p "$work/functions") || return 1
    held=$(od -An -v -tx1 <"$1" | tr -d ' \n') || return 1
    [[ $data && $held == "$data" ]] || { echo 'different grouped fallback' >&2; return 1; }
    target=$(function_bytes 2 "$work/scalar") || return 1
    # The report of this mode has no line end.
    held=$(number "$closure" grouped-frame "$1" "$work/scalar" "$entry" "$target") || return 1
    printf %s "$held"
}
# The image reader refuses a section that the loader could change.
section() {
    local row address size
    reply "$image" index "$work/image" >"$work/index" || return 1
    # Print the row [segment,name,address,size,offset,backed] of the section.
    row=$(sed -n 's/.*"text":\([0-9][0-9]*\),.*"sections":\[\[\([^"]*\)\]\],".*/\1 \2/p' "$work/index" |
        awk '{ n=split($2,rows,/\],\[/); if ($1+0<n) print rows[$1+1] }') || return 1
    IFS=, read -r _ _ address size _ <<<"$row"
    [[ $address =~ ^[0-9]+$ && $size =~ ^[0-9]+$ ]] || { echo 'invalid instruction section' >&2; return 1; }
    printf '[[%s,%s]]' "$address" "$size" >"$work/span" || return 1
    reply "$image" text "$work/image" "$work/span"
}
frame() {
    local size
    select_code "$batch" 2>/dev/null || explain "$batch" || return 1
    function_bytes 1 "$work/body" >/dev/null || return 1
    size=$(number "$closure" frame "$work/body") || return 1
    if [[ $size == 0 ]]; then grouped "$work/body"; else echo "$size"; fi
}
# The caller reader also requires one assertion handler and no second
# batch symbol. It lists the closure, wrapper, batch and handler.
callers() {
    reply "$image" index "$work/image" >"$work/index"
    if ! reply "$closure" caller-select "$work/image" "$work/index" >"$work/names" 2>/dev/null ||
        ! reply "$image" code "$work/image" "$work/names" >"$work/code" 2>/dev/null; then
        explain '*_4main6corpus3runs_0B5_' "$wrapper" =4core9panicking13assert_failedTyhE "$batch"
    fi
    tr -d '[]"' <"$work/code" | tr , '\n' | paste -d ' ' - - >"$work/functions"
    base=$(function_bytes 1 "$work/closure")
    adapter=$(function_bytes 2 "$work/adapter")
    panic=$(function_bytes 4 "$work/panic")
}
case $mode in
    body|entry)
        select_code "${extra:-$batch}" 2>/dev/null || explain "${extra:-$batch}"
        function_bytes 1 "$work/body" >"$work/entry"
        cat "$work/$mode" ;;
    code)
        shift 2
        select_code "$@" 2>/dev/null || explain "$@"
        cat "$work/code" ;;
    text) section ;;
    frame) frame ;;
    grouped-frame) grouped "$extra" ;;
    relink)
        printf '["%s","%s"]' "$wrapper" "$batch" >"$work/names"
        reply "$image" relink "$file" "$extra" "$work/names" ;;
    adapter|adapter-controls)
        reader=${BATCH_ADAPTER:-$(built batch_adapter)}
        select_code "$wrapper" "$batch"
        start=$(function_bytes 1 "$work/adapter")
        target=$(function_bytes 2 "$work/body")
        if [[ $mode == adapter ]]; then reply "$reader" project "$start" "$target" "$work/adapter"
        else reply "$reader" controls "$start" "$target" "$work/adapter"
        fi ;;
    calls)
        callers
        reply "$closure" read "$work/closure" "$base" "$adapter" "$panic" ;;
    lift|lift-controls)
        callers
        depth=$(frame)
        reply "$closure" "$mode" "$work/closure" "$base" "$adapter" "$panic" "$here/Timed.lean.in" "$depth" ;;
esac
finished=yes
