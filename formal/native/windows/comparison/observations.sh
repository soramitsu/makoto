#!/bin/sh
# Exercise the process boundary with archived responses on non-Windows hosts.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
# shellcheck source=/dev/null
. "$here/checks.sh"
bin=$1 cases=$2 io=$3
jq --arg read "$(printf 'read_byte: stdin read failed\n' | hex)" \
    '{mode:"native",fixtures:["pair","octet","workspace","transfer","search","divrem","mask","codec","fill","ledger"],
      read:$read}' cases.json >io-request
"$io" io-request >io-cases
"$bin" probes io-cases >observed
jq '{responses:.}' observed >proposed
"$cases" proposed >runs
jq -e 'length==6' runs >/dev/null
jq '.responses["octet:empty:"][0]+=1' proposed >bad
refuse "$cases" bad

jq '[range(10)|"producer"]' cases.json >builds
printf synthetic >expected-image
jq -cj '.[0][3]' io-cases >expected-run
jq -c '.[]' io-cases >traces
cmp "$here/probes.jsonl" traces
jq -c '.[]' runs >rows
while read -r row; do
    case $(printf %s "$row" | jq -r '.[0]') in
        mixed)
            jq '.[1]="another"' builds >bad
            refuse "$bin" builds bad
            continue ;;
        'changed executable')
            printf changed >observed-image
            test "$("$bin" builds builds)" = ok
            refuse "$bin" source observed-image expected-image
            continue ;;
        expected)
            test "$("$bin" builds builds)" = ok
            test "$("$bin" source expected-image expected-image)" = ok
            printf %s "$row" | jq -cj '.[1]|map(if .=="x" then "78" else . end)' >wrong
            refuse "$bin" source wrong expected-run ;;
        '')
            test "$("$bin" builds builds)" = ok
            test "$(wc -l <traces)" -eq 17
            test "$("$bin" source traces "$here/probes.jsonl")" = ok ;;
        *) exit 1 ;;
    esac
done <rows
echo 'Checked all 17 native response records and six simulated Windows probe runs.'
