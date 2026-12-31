#!/usr/bin/env bash
# Check the retained capacity release and its separate control campaigns.
set -euo pipefail
# shellcheck source=selector_archive.sh
source "$(dirname "$0")/selector_archive.sh"
usage() {
    echo 'usage: room_archive.sh --archive DIR [--chain DIR |'
    echo '       --controls --base DIR --payment DIR --tools DIR [--output FILE] |'
    echo '       --inputs --base DIR --carry DIR --payment DIR --tools DIR]'
}
bad() { usage >&2; exit 2; }
archive='' mode=study base='' carry='' payment='' tools='' chain='' output=''
while (( $# )); do
    option=${1%%=*}
    case $option in
        -h|--help) usage; exit ;;
        --inputs|--controls)
            [[ $mode == study && $1 == "$option" ]] || bad
            mode=${option#--}
            ;;
        --archive|--base|--carry|--payment|--tools|--chain|--output)
            if [[ $1 == *=* ]]; then value=${1#*=}
            else
                [[ $# -ge 2 ]] || bad
                shift
                value=$1
            fi
            [[ $value && $value != --* ]] || bad
            [[ $value == /* ]] || value=$PWD/$value
            if [[ $option == --chain ]]; then [[ $mode == study ]] || bad; mode=chain; fi
            printf -v "${option#--}" %s "$value"
            ;;
        *) bad ;;
    esac
    shift
done
[[ $archive ]] || bad
[[ ! $output || ( $mode == controls && ! -e $output && ! -L $output ) ]] || bad
[[ ! $carry || $mode == inputs ]] || bad
case $mode in
    inputs) [[ $base && $payment && $tools && $carry ]] || bad ;;
    controls) [[ $base && $payment && $tools ]] || bad ;;
    *) [[ ! $base && ! $payment && ! $tools ]] || bad ;;
esac
family=room goals=1635 modules=39
archive_init
if [[ $mode == chain ]]; then
    chain_check() { benchmark room_chain "$archive" --replay "$1"; }
    chain_check "$chain" >"$work/pristine"
    private_copy "$chain" "$work/chain"
    root=$work/chain
    "$mutations" chain "$archive/selfcheck.rs" "$root/main.rs" "$root/kernel.o" \
        "$root/repeat/manifest.json" >"$work/machine-edits"
    reader rehash >"$work/chain-plan"
    while IFS=$'\t' read -r key part label reason; do
        case $part in selfcheck.rs|main.rs|kernel.o|repeat/manifest.json) ;; *) exit 1 ;; esac
        reindex "$root" "$part" "$work/$key"
        reject "$label" "$reason" chain_check "$root"
        restore "$root" "$part"
    done <"$work/chain-plan"
    for file in trials.csv measurement.log; do
        if cmp -s "$root/first/$file" "$root/repeat/$file"; then echo "no-op control $file" >&2; exit 1; fi
        cp "$root/first/$file" "$root/repeat/$file"
    done
    cp "$root/first/manifest.json" "$work/duplicate"
    reindex "$root" repeat/manifest.json "$work/duplicate"
    reject 'duplicated run' 'duplicate trial data' chain_check "$root"
    reader chain
    exit
fi

archive_readers
if [[ $mode == study ]]; then
    run=$archive/room-run
    base=$archive/run
    previous=$archive/pay-run
    tools=$archive/tools
    prepare_study
    study_image project
    benchmark compare "$run" --room --first "$archive/orig-first" --repeat "$archive/orig-repeat" \
        --matched "$archive/matched-first" --matched-repeat "$archive/matched-repeat" \
        --headroom "$archive/headroom-first" --headroom-repeat "$archive/headroom-repeat" \
        --output "$work/comparison" >"$work/table"
    benchmark room_chain "$run" --replay "$archive/chain" >"$work/chain"
    benchmark room_controls "$run" --room --observe >"$work/edge-driver"
    benchmark mixes "$run" --room --headroom --reference >"$work/headroom"
    echo '["_makoto_23niue_fee_reconciliation_14reconciliation_record_batch"]' >"$work/edge-selector"
    "$image" code "$archive/edge/measure" "$work/edge-selector" >"$work/edge-code"
    reader timing
    reader replay >"$work/release-summary"
    echo 'Four release manifests and the eight-file capacity package agree'
    cat "$work/release-summary"
    n=$("$mutations" source-room "$archive" "$catalog")
    [[ $n == 38 ]]
    columns=${COLUMN_CONTROLS:-$(build_reader column_controls)}
    "$columns" archive "$here" "$archive/room-proof" "$archive/memory-controls" >"$work/memory"
    benchmark room_linux --archive "$archive" >"$work/linux"
    reader results
    exit
fi

run=$archive
previous=$payment
if [[ $mode == inputs ]]; then
    mkdir "$work/tools"
    cp "$tools/kamotsu" "$tools/makotoc" "$work/tools/"
    tools=$work/tools
    private_copy "$base" "$work/base"
    private_copy "$payment" "$work/payment"
    private_copy "$carry" "$work/carry"
    base=$work/base
    previous=$work/payment
    carry=$work/carry
fi
input_release "$base" 844 rebuilt
input_release "$previous" 1162 pay
benchmark pay "$base" "$work/expected-payment"
"$transitions" project payment "$catalog" "$previous/package" "$work/expected-payment" \
    "$base/package" >"$work/payment-projection"
prepare_copy
if [[ $mode == controls ]]; then
    projection_controls room
    "$mutations" payment "$previous/$receipt" >"$work/changed"
    reject 'payment receipt order' 'payment receipt' "$transitions" compare room \
        "$catalog" "$work/changed" "$current/$receipt"
    benchmark mixes "$current" --room --matched --reference >"$work/alternate"
    benchmark mixes "$current" --room --headroom --reference >"$work/headroom"
    "$mutations" room "$current/measure" "$work/linked" "$current/kernel.c" "$current/kernel.o" \
        "$work/alternate" >"$work/machine-edits"
    rehashed_controls "$current" room

    mkdir "$work/templates"
    cp "$bench/matched.rs" "$bench/room.rs" "$work/templates/"
    reference() { benchmark mixes "$current" --room --headroom --reference --templates "$work/templates"; }
    reference >"$work/reference"
    cmp "$work/headroom" "$work/reference"
    "$mutations" references "$work/templates/matched.rs" "$work/templates/room.rs" >"$work/template-edits"
    reader templates >"$work/template-plan"
    while IFS=$'\t' read -r key part label reason; do
        case $part in matched.rs|room.rs) ;; *) exit 1 ;; esac
        mv "$work/templates/$part" "$work/saved"
        mv "$work/$key" "$work/templates/$part"
        reject "$label" "$reason" reference
        mv "$work/saved" "$work/templates/$part"
    done <"$work/template-plan"
    benchmark mixes "$current" --room --check-inputs >"$work/after"
    cmp "$work/linked" "$work/after"
    project >"$work/restored"
    cmp "$work/projection" "$work/restored"
    reader controls >"$work/report"
    if [[ $output ]]; then (set -C; cat "$work/report" >"$output"); fi
    cat "$work/report"
    exit
fi

timing=${TIMING_REPLAY:-$(build_reader replay)}
"$timing" "$current/manifest.json" "$current/trials.csv" "$current/measurement.log" >"$work/timing"
"$baseline" inputs "$current" "$tools" "$goals" "$work/recipe" >"$work/after"
cmp "$work/room-manifest" "$work/after"
input_release "$carry" 839 carry
benchmark carry "$base" "$work/expected-carry"
"$transitions" project carry "$catalog" "$carry/package" "$work/expected-carry" \
    "$base/package" >"$work/carry-projection"

witness_name
{ cat "$current/$witness"; printf ' '; } >"$work/changed"
reindex "$current" "$witness" "$work/changed"
reject 'reindexed evidence' 'evidence digest mismatch' "$baseline" inputs "$current" "$tools" "$goals" "$work/recipe"
restore "$current" "$witness"
"$mutations" reassign "$current/$receipt" >"$work/changed"
reindex "$current" "$receipt" "$work/changed"
reject 'reassigned evidence' 'evidence inventory mismatch' "$baseline" inputs "$current" "$tools" "$goals" "$work/recipe"
restore "$current" "$receipt"
"$mutations" payment "$base/$receipt" >"$work/changed"
reject 'baseline order' 'baseline receipt' "$transitions" compare carry "$catalog" "$work/changed" "$carry/$receipt"
"$mutations" added "$base/$receipt" "$carry/$receipt" >"$work/changed"
reject 'new carry goal' 'carry receipt' "$transitions" compare carry "$catalog" "$base/$receipt" "$work/changed"
"$mutations" carry "$carry/measure" "$work/carry-linked" "$carry/kernel.c" "$carry/kernel.o" >"$work/machine-edits"
rehashed_controls "$carry" carry
for name in rebuilt carry; do
    folder=$base
    if [[ $name == carry ]]; then folder=$carry; fi
    "$mutations" uuid "$folder/measure" >"$work/changed"
    reindex "$folder" measure "$work/changed"
    benchmark mixes "$folder" "--$name" --check-inputs >"$work/relinked"
    cmp "$work/$name-linked" "$work/relinked"
    restore "$folder" measure
done
reader inputs
