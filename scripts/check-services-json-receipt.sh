#!/bin/sh
# Compare two independent Makoto implementations of Niue receipt serialization.
#   check-services-json-receipt.sh [--seed PATH] [--kamotsu PATH] [--kasumi DIR] \
#       [--report FILE] [--niue-payments DIR | --fixture FILE]
# The standard library model decodes the two receipt structs. The serde_json
# client checks both object schemas before writing the original payload span.
# Signature validation and receipt issuance are outside this serialization test.
#
# The 150 cases derive from one historical receipt. --niue-payments names the
# local repository that has it (../niue-payments), --fixture a copy of the file.
# --seed names the self-hosted compiler (target/toolchain/makoto-seed).
# --kamotsu also builds the client with a legacy checked compiler and compares
# the replies. --kasumi checks that the historical revision exists in a local
# repository. --report creates a new report file. SANITIZE=1 adds
# AddressSanitizer and UndefinedBehaviorSanitizer. Exit status 1 reports a
# difference and 2 a wrong command.
set -eu
export LC_ALL=C
root=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
. "$root/scripts/services-json/drivers.sh"
FIXTURE='niue-core/tests/fixtures/historical/browser-native-fee-authority-signature.json'
FIXTURE_DIGEST=52eadf87d115e5a8cd51338e8e3a8df69df6f59449dc5a5e2f2d39161df46a85
INPUTS=e9f95348564486e9226ee728c067db0e2e35384d2c566f83c631b5f3413dd334
REFERENCE=52f6392a188452c94f4921325c23dbe845be48f665c404adae9a4cd5832cc7eb
usage() {
    echo "usage: check-services-json-receipt.sh [--seed PATH] [--kamotsu PATH] [--kasumi DIR] [--report FILE] [--niue-payments DIR | --fixture FILE]"
}
niue=
fixture=
while [ "$#" -gt 0 ]; do
    case $1 in
        --seed | --kamotsu | --kasumi | --niue-payments | --fixture | --report)
            if [ "$#" -lt 2 ] || [ -z "$2" ]; then usage >&2; exit 2; fi
            case $1 in
                --seed) seed=$2 ;;
                --kamotsu) kamotsu=$2 ;;
                --kasumi) kasumi=$2 ;;
                --niue-payments) niue=$2 ;;
                --fixture) fixture=$2 ;;
                --report) report=$2 ;;
            esac
            shift 2 ;;
        -h | --help) usage; exit 0 ;;
        *) usage >&2; exit 2 ;;
    esac
done
if [ -n "$niue" ] && [ -n "$fixture" ]; then usage >&2; exit 2; fi
[ -z "$fixture" ] || fixture=$(file "$fixture")
start
if [ -n "$fixture" ]; then
    cp "$fixture" "$work/receipt.json"
else
    niue=${niue:-"$root/../niue-payments"}
    git -C "$niue" show "$NIUE:$FIXTURE" > "$work/receipt.json" || fail "no receipt of revision $NIUE in $niue"
fi
same "$work/receipt.json" "$FIXTURE_DIGEST" "changed Niue receipt fixture"
"$work/compare" cases "$work/receipt.json" > "$work/documents"
same "$work/documents" "$INPUTS" "changed typed receipt corpus"
run_drivers typed t "$REFERENCE"
"$work/compare" typed "$work/receipt.json" "$work/reference.lines" "$work/client.lines" "$work/report" \
    "$INPUTS" "$KASUMI" "$NIUE" "$REFERENCE" "$FIXTURE_DIGEST" "$seed_digest" ${kamotsu:+"$kamotsu_digest"} > "$work/summary"
create_report
cat "$work/summary"
