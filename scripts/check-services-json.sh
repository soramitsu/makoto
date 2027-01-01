#!/bin/sh
# Compare the serde_json client with an independent Makoto service model.
#   check-services-json.sh [--seed PATH] [--kamotsu PATH] [--kasumi DIR] \
#       [--niue-payments DIR] [--report FILE] [--require-parity]
# --seed names the self-hosted compiler (target/toolchain/makoto-seed).
# --kamotsu also builds the client with a legacy checked compiler and compares
# the replies. --kasumi and --niue-payments check that the historical revisions
# exist in local repositories. --report creates a new report file.
# --require-parity also fails on the recorded differences.
#
# The documents are those of the serde_json comparison. services-json/labels.txt
# has a label for each one, in order, from libraries/serde_json/conformance/compare.py
# at revision 924fb0a69. SANITIZE=1 adds AddressSanitizer and
# UndefinedBehaviorSanitizer. Exit status 1 reports a difference and 2 a wrong
# command.
set -eu
export LC_ALL=C
root=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
. "$root/scripts/services-json/drivers.sh"
INPUTS=02f89aecd9390783db1a9387088b2f06b0594034d8438158540ccbf6069ad523
LABELS=13fd04f96135dd436be8795abf5a7a7ed9bae6313c9e674b15dca8558d2bf7f5
REFERENCE=713ac9a4e83e12629e206cf253e248292143b7dedddc2037856c25303bff1e5d
# Pin the exact differences. A change in either direction needs inspection.
DIFFERENCES=dd8db3ff0b93f4edc61bc6deae8437a3e83ca7b01a5f25f2a9cb170115eaca37
usage() {
    echo "usage: check-services-json.sh [--seed PATH] [--kamotsu PATH] [--kasumi DIR] [--niue-payments DIR] [--report FILE] [--require-parity]"
}
niue=
parity=
while [ "$#" -gt 0 ]; do
    case $1 in
        --seed | --kamotsu | --kasumi | --niue-payments | --report)
            if [ "$#" -lt 2 ] || [ -z "$2" ]; then usage >&2; exit 2; fi
            case $1 in
                --seed) seed=$2 ;;
                --kamotsu) kamotsu=$2 ;;
                --kasumi) kasumi=$2 ;;
                --niue-payments) niue=$2 ;;
                --report) report=$2 ;;
            esac
            shift 2 ;;
        --require-parity) parity=1; shift ;;
        -h | --help) usage; exit 0 ;;
        *) usage >&2; exit 2 ;;
    esac
done
[ -z "$niue" ] || revision "$niue" "$NIUE"
start
gzip -dc "$library/conformance/cases/main.records.gz" > "$work/corpus"
"$work/compare" documents "$work/corpus" > "$work/documents"
same "$work/documents" "$INPUTS" "changed corpus"
same "$here/labels.txt" "$LABELS" "changed corpus labels"
run_drivers generic vcr "$REFERENCE"
"$work/compare" generic "$work/documents" "$here/labels.txt" "$work/reference.lines" "$work/client.lines" "$work/report" \
    "$INPUTS" "$KASUMI" "$NIUE" "$REFERENCE" "$seed_digest" ${kamotsu:+"$kamotsu_digest"} > "$work/summary"
cat "$work/summary"
create_report
found=$(sed -n '$s/.* sha256 //p' "$work/summary")
[ "$found" = "$DIFFERENCES" ] || fail "changed service comparison, inspect --report before updating the pin"
if [ -n "$parity" ] && ! grep -q '^0 differences ' "$work/summary"; then
    fail "canonical writer parity remains open"
fi
