#!/bin/sh
# Compare edits separately from attempts to prove the original routines.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
"${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
check=$tmp/target/debug/controls
words=$here/word_cases.json
fixtures=$here/word_fixtures.json
cd "$tmp"
reject() {
    if "$check" word-report "$words" bad > partial 2>error || [ -s partial ]; then
        echo 'Invalid observation passed' >&2
        exit 1
    fi
}
digest() { shasum -a 256 "$1" | cut -d ' ' -f1; }

for group in $(jq -r 'keys[]' "$words"); do
    jq --arg group "$group" '{group:$group,results:(.[$group]|to_entries|map({index:.key,error:"rejected"}))}
         | if .group=="length_write" then .results[-1].error="omega could not prove"
           elif (.group|startswith("crc16")) then .results[-1].error="transition"
           else . end' "$words" > results
    "$check" word-report "$words" results > report
    jq -r --arg group "$group" '.[$group][] | "Rejected " + .label' "$words" > expected
    cmp expected report
    for edit in '.results[0].error=null' 'del(.results[-1])' '.results |= reverse' '.results += [.results[0]]'; do
        jq "$edit" results > bad
        reject
    done
    case "$group" in
        length_write|crc16*)
            jq '.results[-1].error="unrelated failure"' results > bad
            reject ;;
    esac
done
echo 'Checked eight rejection reports, order, counts and failure reasons.'

for input in "$@"; do
    # Resolve relative paths against the invoking directory.
    case $input in /*) ;; *) input=$OLDPWD/$input;; esac
    pin=$(digest "$input")
    jq -e --arg pin "$pin" '.[$pin]' "$fixtures" > fixture
    size=$(wc -c < "$input")
    for group in $(jq -r '.digests | keys[]' fixture); do
        jq -r --arg group "$group" '.[$group] | to_entries[] | "\(.key) \(.value.label)"' "$words" > labels
        : > hashes
        while read -r index label; do
            jq --arg group "$group" --argjson index "$index" '.facts + {$group,$index}' fixture > request
            "$check" edit "$words" request "$input" > packet
            head -n 1 packet | jq -e --argjson i "$index" '.index == $i and .before != .after' >/dev/null
            tail -c "$size" packet > mutant
            printf '%s %s\n' "$(digest mutant)" "$label" >> hashes
        done < labels
        [ "$(digest hashes)" = "$(jq -r --arg group "$group" '.digests[$group]' fixture)" ]
        echo "Matched all $group image edits."
    done
done
