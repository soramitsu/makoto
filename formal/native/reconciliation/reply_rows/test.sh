#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    checker=$tmp/target/debug/reply_rows
else
    checker=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"

reject() {
    if "$checker" "$@" > out 2> err || [ -s out ]; then
        echo "accepted $*" >&2
        exit 1
    fi
    grep -qx "invalid reply sites" err
}

# A small source file exercises declaration boundaries and enum order.
config="$here/../reply_tables/programs.json"
jq -sc '[.[0].both + ["DecodeBitMasks"],.[1]]' "$config" "$here/primitives.json" > names
jq -r '.[0][] | "function \(.) x = {\n    x\n}"' names > defs
cat defs > base
cat >> base <<'SAIL'
enum Constraint = {
    Constraint_NONE,
    Constraint_UNKNOWN}
enum SRType = {SRType_LSL, SRType_RRX}
enum FPRounding = {FPRounding_ZERO}
bitfield FPCRType : bits(64) =
    { RMode : 23..22, Other : 0 }
SAIL
jq -r '.[1][]' names > helpers
cat base helpers > full
cat > model <<'MODEL'
enum zConstraint { zConstraint_NONE, zConstraint_UNKNOWN };
enum zSRType { zSRType_LSL, zSRType_RRX };
enum zFPRounding { zFPRounding_ZERO };
MODEL
"$checker" sources names base defs full model > bodies
jq -e '((.[0] | length)==14) and (.[1].SRType==["SRType_LSL","SRType_RRX"])' bodies > /dev/null
cat base defs > twice
reject sources names twice defs full model
sed 's/23\.\.22/24..23/' full > moved
reject sources names base defs moved model
sed 's/sail_zeros/sail_ones/' full > bad
reject sources names base defs bad model
sed 's/zSRType_LSL, zSRType_RRX/zSRType_RRX, zSRType_LSL/' model > reordered
reject sources names base defs full reordered
cat model model > duplicate
reject sources names base defs full duplicate

# Six supported domains, one deferred carry, and one helper-free argument.
jq -c '
.requests as $r |
[["reply","first_shift_tuple",["field",0,2],["slice",0,5,["join",3,["field",3,2],["field",0,3]]]],
 ["reply",$r[0]],
 ["reply","half",["bits",1,0],["shl",["num",8],["field",22,2]]],
 ["reply","round_mode",["reply","fpcr"]],
 ["reply","vfp_imm",["bits",8,0],["num",16]],
 ["reply","first_bitmasks",["field",4,1],["field",10,6],["field",2,6],["num",0],["num",64]],
 ["reply","first_a32_carry"],["num",0]] as $terms |
[["first_shift_tuple"],[$r[0]],["half"],["fpcr","round_mode"],["vfp_imm"],
 ["first_bitmasks"],["first_a32_carry"],[]] as $keys |
[($terms | map([true,["integer"],["plain",.],[]])),
 [range(8) as $i | range([107,276,40,93,4,30,34,1][$i]) |
    ["d",$i,.,"x","y",$i,$keys[$i]+["ConditionPassed"],[]]],
 $keys,$r]' "$config" > sample
"$checker" sites sample > sites
jq -nc --slurpfile sites sites --slurpfile config "$config" '
  {shifts:[range(128)|[0,.%32]],constraints:[0,0,0,0,0],constants:[range(18)],
   rounding:[range(4)],vfp:[range(768)]} as $b |
  [[$b,$b],$sites[0],2,$config[0].requests]' > render
template="$here/ExecutionRepliesRows.lean.in"
"$checker" render render "$template" > proof
# Golden bytes were projected independently by the original reader.
test "$(shasum -a 256 sites | cut -d' ' -f1)" = 3414436f6fe3efb0d23830cabef73dd78ce17ef14ca8ca7c03c50fbc7776f8c3
test "$(shasum -a 256 proof | cut -d' ' -f1)" = 15cd5093d221715c211b091b2078d0b94b06ff2bcc0547cab5d1f7252db66eff
for edit in \
    '.[1][1]=.[1][0]' \
    '.[1][0][6]|=.[0:1]' \
    '.[0][0][2][1][2][1]=31' \
    '.[0][0][2][1][3][3][1]=4' \
    '.[0][1][2][1][2]=0' \
    '.[0][2][2][1][2][2]=2' \
    '.[0][3][2][1]=["reply","fpcr"]' \
    '.[0][4][2][1][3][1]=8' \
    '.[0][5][2][1][5][1]=2' \
    'del(.[1][0])'
do
    jq -c "$edit" sample > changed
    reject sites changed
done
jq -c 'del(.[0][0].shifts[0])' render > changed
reject render changed "$template"
sed 's/@SITES@/missing/' "$template" > broken
reject render render broken
echo 'Checked primitive declarations, 550 synthetic argument positions, Lean bytes and 17 rejections.'
