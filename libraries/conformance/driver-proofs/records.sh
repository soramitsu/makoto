#!/bin/sh
# Check known answers, boundary lengths and cut records on ten drivers.
#   sh records.sh LIBRARIES [DRIVER...]   default all ten
#   sh records.sh --list
# LIBRARIES is a directory made by verify.sh. BIN selects the Makoto tools.
# SANITIZE=1 adds AddressSanitizer and UndefinedBehaviorSanitizer.
set -eu
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
# The drivers and their numbers of cases
table='blst/conformance 5
blst/conformance/groups 6
chacha20poly1305/conformance 10
iroha_pasta/conformance/group 6
ivm_abi/conformance 33
ivm_artifact_admission/conformance 96
kaigi_zk/conformance 11
ml_dsa/conformance 12
ml_kem/conformance 16
sm2/conformance 41'
if [ "$#" -eq 1 ] && [ "$1" = --list ]; then
    printf '%s\n' "$table" | cut -d ' ' -f 1
    exit 0
fi
if [ "$#" -eq 0 ] || [ ! -d "$1" ]; then
    echo "usage: $0 (LIBRARIES [DRIVER...] | --list)" >&2
    exit 2
fi
libraries=$(CDPATH='' cd "$1" && pwd -P)
shift
# shellcheck disable=SC2046
[ "$#" -gt 0 ] || set -- $(printf '%s\n' "$table" | cut -d ' ' -f 1)
. "$here/common.sh"

drive() {
    result=0
    alone "$work/driver" "$@" > "$work/output" 2> "$work/errors" || result=$?
}
total=0
failures=0
for driver do
    count=$(printf '%s\n' "$table" | awk -v driver="$driver" '$1 == driver { print $2 }')
    [ -n "$count" ] || fail "$driver is not one of the ten drivers."
    source=$libraries/$driver
    build "$source" driver
    rm -f "$work"/cases/*
    mkdir -p "$work/cases"
    case $driver in
        blst/conformance) set -- "$source"/vectors/*/*.json ;;
        ml_dsa/conformance) set -- "$source/known-answers.bin" ;;
        ml_kem/conformance) set -- "$source/known_answers.json" ;;
        *) set -- ;;
    esac
    "$work/tool" records "$driver" "$work/cases" "$@" > "$work/table"
    [ "$(wc -l < "$work/table")" -eq "$count" ] || fail "$driver needs $count cases."
    while read -r number status kind; do
        data=$work/cases/$number.in
        want=$work/cases/$number.out
        case $kind in
            input | output) drive < "$data" ;;
            file)
                rm -f "$work/written"
                drive "$data" "$work/written" < /dev/null
                ;;
            one) drive "$data" < /dev/null ;;
            none) drive < /dev/null ;;
        esac
        same=true
        case $kind in
            output) cmp "$want" "$work/output" >&2 || same=false ;;
            file) cmp "$want" "$work/written" >&2 || same=false ;;
        esac
        if [ "$result" -ne "$status" ] || [ "$same" = false ]; then
            head -c 240 "$work/errors" >&2
            fail "$driver case $number, $(wc -c < "$data" | tr -d ' ') bytes, expected exit $status, got $result."
        fi
        total=$((total + 1))
        [ "$status" -eq 0 ] || failures=$((failures + 1))
    done < "$work/table"
    echo "$driver passed $count cases"
done
echo "$total process runs, $failures expected nonzero exits"
