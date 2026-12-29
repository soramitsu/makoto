#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    checker=$dir/target/debug/operand_catalog
else
    checker=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$dir"
jq -cnf "$here/corpus.jq" > corpus
for name in primary reads render; do
    jq -c ".$name" corpus > "$name"
done
awk 'BEGIN {
  print "def a311 : Slot := .other"
  for (i=0;i<4651;i++) printf "  [a%d,a311],\n",i%311
}' > rows

run() {
    case "$1" in
        primary) "$checker" primary primary rows ;;
        reads) "$checker" reads reads ;;
        render) "$checker" render render "$here/OperandCorpus.lean.in" ;;
        *) exit 1 ;;
    esac
}
match() {
    run "$1" > actual
    test "$(shasum -a 256 actual | cut -d' ' -f1)" = "$2"
}
reject() {
    if run "$1" > refused 2> reason || [ -s refused ]; then
        echo "accepted changed $1" >&2
        exit 1
    fi
    grep -qx 'invalid operand catalog' reason
}

# Independent source reader, multiplicity comparison and complete Lean emitter.
match primary b82e49917cc26e6f8042debcebfbeecd72f17d9cbcb23981c6f227609844f8ab
match reads 925224eaef6396ca5c7a578fb0f76f8daeb1a4ce30081f31410627ebb0f626f6
match render 58824938aac41ad3eb1a6ddfeac3acc1920c7b6ae5a067d8ce6aebbe8296e9ec
while read -r name edit; do
    mv "$name" original
    jq -c "$edit" original > "$name"
    reject "$name"
    mv original "$name"
done < "$here/edits.txt"
mv rows original
for edit in '1s/a311/a1/' '2s/a0/a1/' '2s/a311/a310/'; do
    sed "$edit" original > rows
    reject primary
done
cat original > rows
echo 'def a312 : Slot := .other' >> rows
reject primary
echo 'Matched 4,651 parent rows, 1,154 selector uses, 4,817 Lean programs and 34 refusals.'

# Compose a separate complete decoder inventory. Here the common call
# shapes deliberately share programs. Compare the finished tables and
# source independently of the 4,817-program emitter fixture above.
jq -cSf "$here/plan.jq" corpus > plan
jq -c '[.rules,.primary,.calls,.dimensions,.sites]' plan > input
{
    echo 'def a311 : Slot := .other'
    jq -r '.primary[]| "  [" + (map(if .[0]=="other" then "a311" else "a"+(.[1]|tostring) end)|join(","))+ "],"' plan
} > parent
compose() {
    "$checker" complete "$1" parent "$here/OperandCorpus.lean.in"
}
compose input > actual
head -n 1 actual | jq -cS . > tables
tail -n +2 actual > source
test "$(shasum -a 256 tables | cut -d' ' -f1)" = 6410612c6e97aed0e776c3a3a306ea2fe68a683e354d1b3cb651f1c78eb1fea5
test "$(shasum -a 256 source | cut -d' ' -f1)" = ece3b35e3340d4f19d77895bbeb9b514938ed7acf4341332073db0d576ca519a
while read -r edit; do
    jq -c "$edit" input > bad
    if compose bad > refused 2> reason || [ -s refused ]; then
        echo "accepted $edit" >&2
        exit 1
    fi
    grep -qx 'invalid operand catalog' reason
done < "$here/plan-edits.txt"
echo 'Matched 74,449 positions in 11,235 calls, nine internal controls and 22 changed inputs.'
