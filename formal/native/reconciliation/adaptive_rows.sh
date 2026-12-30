#!/usr/bin/env bash
# Supply only authenticated releases, Core rows and batch bytes to the
# independent formula observer. Candidate certificates are replayed by
# the usual proof driver, including when producing a new directory.
set -euo pipefail
# shellcheck source=reservation_host.sh
source "$(dirname "$0")/reservation_host.sh"
invalid() {
    echo 'usage: adaptive_rows.sh MACHINE --accepted NAME | --row NAME | --rows NAMES... | --sample NAME --body FILE --layout FILE' >&2
    echo '       adaptive_rows.sh MACHINE --certify default|NAME (--produce DIR --cadical EXE | --replay DIR) [--mutations]' >&2
    exit 2
}
(( $# >= 3 )) || invalid
machine=$1 mode=$2 name=$3
shift 3
names=()
if [[ $mode == --rows ]]; then
    names=("$name" "$@")
    set --
fi
body='' layout='' evidence='' solver='' create='' changes=false
while (( $# )); do
    if [[ $1 == --mutations ]]; then changes=true; shift; continue; fi
    (( $# > 1 )) && [[ $2 ]] || invalid
    case $1 in
        --body) body=$2 ;;
        --layout) layout=$2 ;;
        --cadical) solver=$2 ;;
        --produce|--replay)
            [[ ! $evidence ]] || invalid
            evidence=$2
            if [[ $1 == --produce ]]; then create=yes; fi ;;
        *) invalid ;;
    esac
    shift 2
done
case $mode in
    --accepted|--rows|--row) [[ ! $body$layout$evidence$solver ]] || invalid ;;
    --sample) [[ $body && $layout && ! $evidence$solver ]] || invalid ;;
    --certify)
        [[ $evidence && ! $body$layout ]] || invalid
        [[ ( $create && $solver ) || ! $create$solver ]] || invalid ;;
    *) invalid ;;
esac

reservation_init
reader=${ADAPTIVE_RELEASE:-$(build_reader adaptive_release)}
python=${PYTHON:-python3.12}
cp "$here/adaptive_release/pins.json" "$work/pins.json"
printf '{"mutations":%s}' "$changes" >"$work/options"
run() { "$reader" "study-$1" "$work" "${2:--}" "${3:--}"; }
observe() {
    if [[ $changes == true ]]; then set -- "$@" --mutations; fi
    "$python" -OB "$here/adaptive_proof.py" "$@"
}
accept() {
    case $1 in adaptive|valid-first|payment-first|residual|leading|collected) ;; *) invalid ;; esac
    run pins "$1" >"$work/pins"
    "$reader" release "$machine/$1" "$work/pins"
}
rows() {
    local dir=$1 key folder sep=''
    shift
    printf '[' >"$work/builds"
    for key in "$@"; do
        accept "$key" >"$work/receipt"
        folder=$work/$key
        mkdir "$folder"
        cp "$work/receipt" "$folder/release"
        cp "$machine/$key/package/target/release/niue_fee_reconciliation" "$folder/artifact"
        run functions "$key" >"$folder/functions"
        if [[ $solver ]]; then
            observe --row-formula "$key" "$folder/functions" "$dir/$key" --cadical "$solver" >"$folder/row"
        else
            observe --row-formula "$key" "$folder/functions" "$dir/$key" >"$folder/row"
        fi
        printf '%s"%s"' "$sep" "$key" >>"$work/builds"
        sep=,
    done
    echo ']' >>"$work/builds"
    run rows - "$dir"
}
case $mode in
    --accepted) accept "$name" ;;
    --sample)
        accept "$name" >"$work/release"
        cp "$body" "$work/body"
        run sample-body "$name" >"$work/selected"
        observe --sample-graph "$work/selected" "$layout" >"$work/sample"
        run sample "$name" ;;
    --row)
        rows "$machine/$name/core-rows" "$name" >"$work/single"
        run one "$name" ;;
    --rows)
        rows "$machine/core-rows" adaptive valid-first >"$work/combined"
        for key in "${names[@]}"; do
            rows "$machine/$key/core-rows" "$key" >"$work/single"
            run append >"$work/all"
            mv "$work/all" "$work/combined"
        done
        cat "$work/combined" ;;
    --certify)
        if [[ $create ]]; then mkdir "$evidence"; fi
        if [[ $name == default ]]; then rows "$evidence" adaptive valid-first
        else rows "$evidence" "$name"
        fi ;;
esac
