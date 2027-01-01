#!/bin/sh
# Repeat the text steps of the retired scripts on small listings, the real
# runtime source and the committed Lean modules. The expected digests and
# refusals come from the original functions.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
# macOS sh can leave with status 0 after an unset variable.
finished=
trap 'status=$?; rm -rf "$tmp"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    reader=$tmp/target/debug/runtime_sources
else
    reader=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
digest() {
    if command -v sha256sum >/dev/null; then sha256sum | cut -c1-64
    else shasum -a 256 | cut -c1-64
    fi
}
cases=$here/fixtures/cases.json
mkdir "$tmp/run" "$tmp/run/drivers" "$tmp/run/mops_observer"
cd "$tmp/run"
for name in original.c before.ll after.ll model.ll trial.ll; do gzip -dc "$here/fixtures/$name.gz" >"$name"; done
cp "$here/mixed.json" "$here/repair.json" "$here/RuntimeRepairRows.lean.in" .
for name in runtime_mixed_probe.c runtime_repair_probe.c mops_observer/choices.c.in RuntimeRepairFixed.lean \
    RuntimeRepairDefects.lean RuntimeRepairGuards.lean RuntimeMixedModel.lean RuntimeMixedProof.lean \
    RuntimeMixedMore.lean; do
    cp "$here/../$name" "$name"
done
cat RuntimeMixedModel.lean RuntimeMixedMore.lean >quoted.lean
"$reader" apply repair.json repair original.c >candidate.c
"$reader" apply repair.json proposal candidate.c >proposal.c
"$reader" probe mixed.json runtime_mixed_probe.c >probe.c
test "$(digest <candidate.c)" = "$(jq -r '.pins["sail.c"]' repair.json)"
test "$(digest <proposal.c)" = "$(jq -r '.pins["proposed sail.c"]' repair.json)"
test "$("$reader" names mixed.json wrong | wc -l)" -eq "$(jq '.wrong|length' mixed.json)"

# Each recorded entry is named in a present source of its program or listed
# under "issued". An entry that has a source does not belong there.
jq -r '.recorded[]|.[1] as $k|.[2]|split(",")[]|select(.!="")|$k+" "+.' repair.json | sort -u >entries
while read -r program entry; do
    jq -r --arg k "$program" '.programs[$k][]' "$here/drivers.json" >sources
    : >text
    while read -r name; do cat "$here/../$name" >>text; done <sources
    named=0
    grep -qw -e "$entry" text || named=$?
    [ "$named" -le 1 ] || exit 1
    issued=$(jq --arg k "$program" --arg e "$entry" '(.issued[$k]//[])|index($e)!=null' "$here/drivers.json")
    case $named$issued in
        0false|1true) ;;
        *) echo "$program and $entry: named status $named, issued $issued" >&2; exit 1 ;;
    esac
done <entries
test "$(wc -l <entries)" -gt 0

n=0
total=$(jq length "$cases")
while [ "$n" -lt "$total" ]; do
    jq -c --argjson i "$n" '.[$i]' "$cases" >case
    # Files that belong to this case, one of them perhaps an edited copy.
    jq -r '(.files//{})|keys[]' case >names
    while read -r name; do jq -j --arg k "$name" '.files[$k]' case >"$name"; done <names
    file=$(jq -r '.edit[0]//empty' case)
    if [ -n "$file" ]; then
        jq -Rsj --slurpfile c case '$c[0].edit as $e|split("\n")
            |.[0:$e[1]]+$e[3]+.[$e[1]+$e[2]:]|join("\n")' "$file" >changed
        if cmp -s "$file" changed; then echo "case $n has no change" >&2; exit 1; fi
    fi
    set --
    count=$(jq '.run|length' case)
    k=0
    while [ "$k" -lt "$count" ]; do
        set -- "$@" "$(jq -r --argjson k "$k" '.run[$k]' case)"
        k=$((k+1))
    done
    code=0
    "$reader" "$@" >out 2>reason || code=$?
    if [ "$(jq 'has("digest")' case)" = true ]; then
        if [ "$code" != 0 ] || [ "$(digest <out)" != "$(jq -r .digest case)" ]; then
            echo "case $n differs: $*" >&2
            exit 1
        fi
    else
        # The script had no reason of its own for some malformed text. "own"
        # is the reason of this package.
        wanted=$(jq -r 'if .refusal=="" then .own//"" else .refusal end' case)
        if [ -z "$wanted" ] || [ "$code" != 1 ] || [ -s out ] || [ ! -s reason ] || [ "$(cat reason)" != "$wanted" ]; then
            echo "case $n is not refused: $*" >&2
            exit 1
        fi
    fi
    n=$((n+1))
done
test "$n" -gt 0
echo "Matched $n results and refusals."
finished=yes
