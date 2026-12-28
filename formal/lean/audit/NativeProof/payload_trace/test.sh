#!/bin/sh
# Use a history exported by kvstore_controls.py --lean --export-history.
set -eu
if [ "$#" != 1 ]; then
    echo "Usage: $0 HISTORY" >&2
    exit 2
fi
history=$(CDPATH='' cd -- "$1" && pwd -P)
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
if [ -z "${PAYLOAD_TRACE:-}" ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    PAYLOAD_TRACE=$work/target/debug/payload_trace
fi
cd "$work"
cases=$history/table_cases.json
owners=$history/payload_owners.json
reject() {
    if "$PAYLOAD_TRACE" "$@" > out 2> err || [ -s out ]; then
        echo "unexpected payload acceptance" >&2
        exit 1
    fi
    grep -q 'invalid payload input or ownership trace' err
}
"$PAYLOAD_TRACE" predict "$cases" > expected
cmp "$owners" expected
jq -S . "$owners" > reordered
"$PAYLOAD_TRACE" check "$cases" reordered > checked
cmp expected checked
for edit in '.[0].attempts=false' '.[3].previous=null' '.[10].capacity=[]' '.[7].reply="error"' \
            '.[4].key=[255]' '.[17].buckets=[]' 'del(.[34])'; do
    jq -c "$edit" "$cases" > bad
    reject predict bad
done
for edit in '.calls[0].key=true' '.calls[3].previous=null' '.calls[4].buckets[2][0]=[4,4]' \
            '.calls[6].inside=[10,9]' '.calls[9].retired=[]' '.calls[15].buckets[1][0][0]=29' \
            '.calls[21].inside=[38]' '.calls[22].caller=[36,39]' '.calls[24].grant=28' \
            '.cleanup[35]=[]' '.payload_cleanup[5]=[3,4,5,5]' '.payload_cleanup[35]=[4]'; do
    jq -c "$edit" "$owners" > bad
    reject check "$cases" bad
done
printf ' ' > bad
cat "$history/process.c" >> bad
reject keys bad
echo 'Matched all payload owners and cleanup prefixes. Rejected changes to the observations, ownership and C.'
