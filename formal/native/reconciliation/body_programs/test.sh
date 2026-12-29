#!/bin/sh
# Golden outputs use the original readers on small synthetic bodies.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/body_programs
else
    bin=$1
fi
cd "$tmp"
reject() {
    if "$bin" "$@" > out 2> err || [ -s out ]; then
        echo "unexpected acceptance of $*" >&2
        exit 1
    fi
    grep -q 'invalid instruction' err
}
matches() {
    test "$(shasum -a 256 "$1" | cut -d' ' -f1)" = "$2"
}
fixtures=$here/fixtures
carry=$here/carry-sections.json
edits=$here/carry-edits.json
register=$here/register-edits.json
base=$fixtures/base.txt
prelude=$fixtures/prelude.txt
model=$fixtures/model.txt
"$bin" carry-parts "$carry" "$base" "$prelude" "$model" > parts
matches parts 2800a2c1750bf9210a47793178d86bb2f55983b31fdea40b07d801f941201cf0
"$bin" carry-project parts "$carry" > observed
matches observed f70a2913e66bbe9b946be9a5e99454c07cc1e3d0180fd421cb018f86a973911d
"$bin" carry-module observed > module
matches module dc09a975760d30154a5669739b9b5c7714a5bfda0d3a25d35ab024ccd267f7dc
"$bin" carry-controls parts "$carry" "$edits" > controls
matches controls 54ca7730a586d96aad8d1ed5e5cbbe45649d07cb957436813da9a71a3f4a9473
test "$(grep -c '^theorem ' controls)" = 17

# Selectors must be unique, forward and complete.
cat "$base" "$base" > duplicated
reject carry-parts "$carry" duplicated "$prelude" "$model"
sed 's/val AddWithCarry :/val Altered :/' "$base" > missing
reject carry-parts "$carry" missing "$prelude" "$model"
sed 's/void finish_zIsZero/void swapped/' "$model" > missing
reject carry-parts "$carry" "$base" "$prelude" missing
jq -c '.[0][3:5] |= reverse' "$carry" > reversed
reject carry-parts reversed "$base" "$prelude" "$model"
printf 'zConstrainUnpredictableBool\n' > choice
cat "$model" >> choice
reject register-parts "$carry" "$base" "$prelude" choice "$base"
"$bin" register-parts "$carry" "$base" "$prelude" "$model" "$base" > selected
cmp selected parts

for edit in \
    '.zIsZero |= gsub("zghz3152";"zghz35355")' \
    '.zIsZero |= sub("startup_zIsZero";"missing")' \
    '.zAddWithCarry |= sub("cleanup_7437: ;";"finish_match_7434: ;")' \
    '.zAddWithCarry |= sub("goto cleanup_7437;";"goto unresolved_999;")' \
    '.zAddWithCarry |= sub("cleanup_7437: ;";"cleanup_7437: ;\n  goto cleanup_7437;")' \
    '.zAddWithCarry |= sub("__label__ cleanup_7437, ";"__label__ ")'
do
    jq -c "$edit" parts > bad
    reject carry-project bad "$carry"
done
for edit in '.[0][2] = "absent"' '.[0][4] = 2' '.[0][5][4] = .[0][5][3]' \
    '.[0][0] = .[1][0]' '.[1:]' '.[2][3] = .[2][2]'
do
    jq -c "$edit" "$edits" > bad
    reject carry-controls parts "$carry" bad
done

# Give each register edit the expected number of independent anchors.
jq -c 'reduce .[] as $e ({}; .[$e[1]] = (
    (.[$e[1]] // "") as $text |
    ($text | split($e[2]) | length) as $pieces |
    $text + ((" " + $e[2]) * ($e[4] - ([$pieces - 1, 0] | max)))) )' "$register" > sections
matches sections b0a40fc7af4b3b4412101e37fb35ec638e0faf6cf044d0454d87fb7661396e9c
"$bin" changes sections "$register" > changed
matches changed 1fb1e7a60b610a45f9b96e2944a4b22c8a7df157b2e6bddf921f16973fec26c1
jq -c '.[0][4] = 2' "$register" > bad
reject changes sections bad

# Exercise the printer separately from actual register projection. Each
# semantic fixture changes one field. Structural failures arrive as null.
jq -c '{read:"[]", write:"[]", xRead:"fixture", xSet:"fixture", vRead:"fixture",
        vPart:"fixture", vSet:"fixture"} as $row |
       {sail:$row,generated:$row} as $original |
       [$original, [.[] | . as $e |
         if .[5] == null then null elif .[5] == "same" then $original
         else (if (.[1] | startswith("z")) then "generated" else "sail" end) as $side |
            $original | .[$side][$e[5][0]] = "altered" end]]' "$register" > models
jq -c '.[0]' models > base
"$bin" register-module base > module
matches module be1f80d1a612ac6f7a878f8bc9f4a4f97c6c003ee0a0758034567f0546c306d8
"$bin" register-controls models "$register" > verdicts
matches verdicts fd91cd0558d89fc1fc8dbc25ccd1347b7018a6e9f306dcacac9229d9b88f732e
for edit in '.[1][0] = .[0]' '.[1][18] = null' '.[1][19] = null' \
    '.[1][19] = .[0]' '.[1][19].generated.read = "different"' \
    '.[1][19].sail.write = "different"' '.[1] |= .[1:]'
do
    jq -c "$edit" models > bad
    reject register-controls bad "$register"
done

# Validate the axiom list of every expected theorem, independently of
# intervening output, extra diagnostics or the order of the reports.
cat > reports <<'JSON'
["CarryBody","'NiuePay.CarryBody.signed' depends on axioms: [propext, Quot.sound, Classical.choice]\r\ndiagnostic\u2028'NiuePay.CarryBody.agrees' does not depend on any axioms\n",["agrees","signed"]]
JSON
test "$("$bin" axioms reports)" = ok
for edit in '.[1] += .[1]' '.[1] |= sub("propext";"sorryAx")' \
    '.[1] |= sub("propext, Quot.sound, Classical.choice";"")' \
    '.[1] |= sub("propext, ";"propext,")' '.[2] += ["missing"]' \
    '.[0] = "RegisterBody"'
do
    jq -c "$edit" reports > bad
    reject axioms bad
done
cat > loop <<'C'
for (size_t r=0; r<32; r++)
        mpz_import(*z_Z.data[r].bits, 2, -1, 8, 0, 0, regs+V+2*r);
C
test "$("$bin" adapter loop)" = ok
cat loop loop > duplicate
reject adapter duplicate
sed 's/2, -1/1, -1/' loop > changed
reject adapter changed
echo "body_programs passed synthetic sections, 50 mutations, reports and adapter checks"
