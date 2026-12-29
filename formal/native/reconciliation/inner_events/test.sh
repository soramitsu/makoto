#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    checker=$tmp/target/debug/inner_events
else
    checker=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
config=$here/events.json
jq -cn --slurpfile config "$config" -f "$here/corpus.jq" > corpus
"$checker" corpus corpus "$config" > adapted
test "$(shasum -a256 adapted | cut -d' ' -f1)" = 2dc16c081522f1f71e16af611160dc7ae35fced9222bedb42b9a9533b6be63b1
jq -c 'map(.[1]|split("\n")|.[:-1])' adapted > lines
"$checker" mark lines "$config" > marked
jq -e '.[0] | startswith("    if vmrs(reg) then {\nexecute_#throw(Error_Undefined())\n")
       and contains("\nexecute_#site_assert(constraint(")' marked >/dev/null

# Include every helper name. Keep the expected ordinals independent of
# the reader and include nested parentheses and a quoted location.
jq -c --slurpfile names "$config" '. + [$names[0][2] | map("execute_#"+.+"()")]' "$here/source.json" > source
jq -c --slurpfile names "$config" '. + [$names[0][2] | map("z"+.+"(UNIT);")]' "$here/generated.json" > generated
"$checker" source source "$config" > sail
"$checker" generated generated "$config" > c
jq -e --slurpfile names "$config" '
  .[0] == [[0,"Undefined",""],[1,"Unpredictable","A(B)"],[2,"See","\"x\""],
           [3,"assert","x == 3"],[4,"call","execute_x(x)"]] and
  .[1] == [[0,"CheckMOPSEnabled","CheckMOPSEnabled()"]] and
  .[2] == ($names[0][2] | to_entries|map([.key,.value,.value+"()"]))' sail >/dev/null
jq -e --slurpfile names "$config" '
  .[0] == [[1,"Undefined",""],[2,"Unpredictable","A(B)"],[3,"See","\"x\""],
           [4,"assert","zarg"],[5,"call","zu = zexecute_x(zx);"]] and
  .[1] == [[0,"CheckMOPSEnabled","zu = zCheckMOPSEnabled(UNIT);"]] and
  .[2] == ($names[0][2] | to_entries|map([.key,.value,"z"+.value+"(UNIT);"]))' c >/dev/null

reject() {
    jq -c "$2" "$1" > changed
    if "$checker" "$1" changed "$config" > out 2> err || [ -s out ]; then
        echo "accepted $2" >&2
        exit 1
    fi
    grep -qx 'invalid decoder events' err
}
while read -r edit; do reject corpus "$edit"; done < "$here/edits.txt"
reject source '.[0][0] |= sub("Undefined";"Unknown")'
reject source '.[1][0] = "execute_#EndOfInstruction(CheckMOPSEnabled())"'
reject generated '.[0][0] = "zx = zCheckMOPSEnabled(zDecodeBitMasks());"'
echo 'Matched decoder fields, calls, pruned labels, three exceptions and eight helper kinds. Rejected 26 changes.'
