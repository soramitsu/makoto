#!/bin/sh
# Check the launcher, linker and table reader with the conic, radial and
# geometry families. The general family has its own check in ../general.
# check.sh [DIRECTORY_WITH_THE_SELF_HOSTED_TOOLS]
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
MAKOTO_TOOLS=${1:-$root/target/toolchain}
export MAKOTO_TOOLS
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-plane-check.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
finish() { for job in $jobs; do wait "$job"; done; jobs=''; }
jobs=''
mkdir "$tmp/parts" "$tmp/out"
for part in learn-publish link exam-input conic-rows conic-learn-input radial-rows radial-learn-input \
    geometry-rows geometry-learn-input; do
    sh "$here/build.sh" "$MAKOTO_TOOLS/makoto-seed" "$tmp/parts/$part" "$part" & jobs="$jobs $!"
done
finish
LEARN_PARTS=$tmp/parts
export LEARN_PARTS

# learn FAMILY MODULE FUNCTION OPTION...
learn() {
    family=$1 module=$2 name=$3
    shift 3
    sh "$here/../$family/learn.sh" "$here/cases" --item "$module::$name" --as "$module::learned_$name" \
        --compare --out "$tmp/out/$name" "$@" > "$tmp/$name.log"
}
learn conic shapes ellipse --probes 64 & jobs="$jobs $!"
learn conic shapes disk --probes 64 & jobs="$jobs $!"
learn conic shapes band --probes 64 & jobs="$jobs $!"
learn conic shapes both --probes 4 & jobs="$jobs $!"
learn conic shapes flat --probes 16 & jobs="$jobs $!"
finish
learn radial rings target --probes 128 & jobs="$jobs $!"
learn radial rings narrow & jobs="$jobs $!"
learn radial rings corner --probes all & jobs="$jobs $!"
learn radial rings thin --probes 4096 --probe-prior subunit --probe-shift 3,250 & jobs="$jobs $!"
learn radial rings cropped --probes 16384 --probe-prior clipped & jobs="$jobs $!"
finish
for name in tilted folded largest edge; do learn geometry trees $name & jobs="$jobs $!"; done
finish
for name in differ levels; do learn geometry trees $name & jobs="$jobs $!"; done
learn geometry trees gate --probes all & jobs="$jobs $!"
learn geometry trees steady --probes 16 & jobs="$jobs $!"
finish

# The learned bodies, and nothing else in the package, may differ.
model() {
    sed -n 's/.*"model":\({.*}\),"probes":{.*"used":\([0-9]*\),"stop":"\([a-z-]*\)".*"check":{"inputs":\([0-9]*\),"contract":true,"compared":true}}$/\2 \3 \4 \1/p' \
        "$tmp/out/$1/learn.json"
}
for case in shapes/ellipse shapes/disk shapes/band shapes/both shapes/flat \
    rings/target rings/narrow rings/corner rings/thin rings/cropped \
    trees/tilted trees/folded trees/largest trees/edge trees/differ trees/levels trees/gate trees/steady; do
    module=${case%/*} name=${case#*/}
    for file in Kamotsu.toml src/curve.mkt src/shapes.mkt src/shapes.spec.mkt src/rings.mkt src/rings.spec.mkt \
        src/trees.mkt src/trees.spec.mkt; do
        [ "$file" = "src/$module.mkt" ] || cmp "$here/cases/$file" "$tmp/out/$name/$file"
    done
    diff "$here/cases/src/$module.mkt" "$tmp/out/$name/src/$module.mkt" > "$tmp/diff" && exit 1
    [ "$(grep '^<' "$tmp/diff")" = "< $(grep "^pub fn learned_$name(" "$here/cases/src/$module.mkt")" ]
    printf '%s %s\n' "$name" "$(model "$name")"
done > "$tmp/models"
cmp "$tmp/models" "$here/cases/models"
has() { grep -q -e "$1" "$2" || { echo "missing from ${2##*/out/}: $1" >&2; exit 1; }; }
# The center of the innermost ring is the one surprise among these calls.
has '"policy":"radial-v3","budget":128,.*"checks":\[{"kind":"center","query":38,"index":25227,"predicted":-300,"observed":-5,"alternatives":0}\]' "$tmp/out/target/learn.json"
has '"policy":"radial-subunit-v1","budget":4096,.*"shift":\[3,250\],"first_difference":[0-9]*,' "$tmp/out/thin/learn.json"
# Each query and the number of cuts that it left, as an independent
# implementation chose them.
has '"policy":"projected-cuts-v1","budget":64,"used":10,"stop":"agreement","pool_size":65536,"indices":\[0,65535,255,15,3,4,3848,12296,4104,4096\],"remaining":\[856,360,128,64,32,16,8,4,2,1\],"refinements":0}' "$tmp/out/differ/learn.json"
has '"policy":"projected-cuts-v1","budget":64,"used":23,"stop":"agreement","pool_size":65536,"indices":\[0,65535,210,596,5675,1302,11,2819,1025,1539,1030,776,8,4,5,7,4361,4617,5131,519,262,1289,2306\],"remaining":\[18605,11726,5863,2932,1466,733,367,183,91,46,23,11,5,3,2,1,0,0,0,0,0,0,0\],"refinements":7}' "$tmp/out/folded/learn.json"
has '"policy":"all","budget":2048,"used":2048,"stop":"complete"' "$tmp/out/gate/learn.json"
has '"policy":"radial-clipped-v1","budget":16384,.*"shift":null,"first_difference":292,' "$tmp/out/cropped/learn.json"

refused() { cat "$tmp/refused" >&2; echo "unexpected answer: $*" >&2; exit 1; }
expect() {
    wanted=$1 text=$2
    shift 2
    status=0
    "$@" > "$tmp/refused" 2>&1 || status=$?
    [ "$status" -eq "$wanted" ] && grep -q -e "$text" "$tmp/refused" || refused "$status" "$@"
}
"$MAKOTO_TOOLS/makoto-package" source "$here/cases" > "$tmp/cases"
link() { "$tmp/parts/link" learn "$1" "$2" "$tmp/parts/conic-learn-input" 2 < "$tmp/cases"; }
expect 1 'accept every input' link shapes::limited shapes::learned_limited
expect 1 'no effects' link shapes::loud shapes::learned_loud
expect 1 'needs an ensures' link shapes::unchecked shapes::ellipse_side
expect 1 'same two features' link shapes::wide shapes::learned_wide
expect 1 'same two features' link shapes::three shapes::learned_three
expect 1 'same two features' link shapes::ellipse shapes::learned_checks
expect 1 'same two features' link shapes::missing shapes::learned_checks
expect 1 'different functions' link shapes::ellipse shapes::ellipse
expect 1 'different functions' link shapes::disk curve::inside
expect 1 'MODULE::FUNCTION' link shapes::disk::x shapes::learned_disk
expect 1 'no such module' link other::disk other::learned_disk
many() { "$tmp/parts/link" learn "$1" "$2" "$tmp/parts/geometry-learn-input" narrow < "$tmp/cases"; }
expect 1 'more than 65,536 different inputs' many trees::many trees::learned_many
expect 1 'at most 16 features' many trees::crowd trees::learned_crowd
expect 1 'at most 16 features' many trees::long trees::learned_long
expect 1 'need the same features' many trees::tilted trees::learned_folded
# A model that does not match its own description is never written.
write() {
    printf '%s\n' "$1" > "$tmp/model"
    "$tmp/parts/link" write shapes::steps shapes::learned_steps "$tmp/model" "$limits" < "$here/cases/src/shapes.mkt"
}
limits=2
write '3 5 6 2 1 9 1 0' > "$tmp/written"
has '^    if vq <= 9i64 { return 1; }$' "$tmp/written"
for text in '' 1 '1 2 3' '1 x' '1  2' '4 1' '2 5 6 1 0 1 9 1' '3 5 6 3 1 9 1 0' '3 5 6 2 2 9 1 0' \
    '3 5 6 2 0 1' '3 5 6 2 7 1 2 3 4 5 6 7 0 1 0 1 0 1 0 1'; do
    expect 1 'not linked' write "$text"
done

# Trees list their coordinates, then their nodes from the root.
limits=narrow
write '4 2 2 0 0 3 1 -2 2 0 -1 1 -1 1 17 2 -4 0 6 0 7 0 8' > "$tmp/written"
has '^    let vp0 = vx0 \* 3i64 - vx1 \* 2i64;$' "$tmp/written"
has '^        if vp1 <= -4i64 {$' "$tmp/written"
for text in '4 1' '4 3 1 0 0 1 1 1 1 5 0 1 0 2' '4 2 0 0 7' '4 2 1 3 0 1 1 1 1 5 0 1 0 2' '4 2 1 0 2 1 1 1 1 5 0 1 0 2' \
    '4 2 1 0 0 1 -1 1 1 5 0 1 0 2' '4 2 1 0 0 65 1 1 1 5 0 1 0 2' '4 2 1 0 0 0 1 0 1 5 0 1 0 2' '4 2 1 2 0 1 0 1 1 5 0 1 0 2' \
    '4 2 1 0 0 1 1 1' '4 2 1 0 0 1 1 1 1 5 0 1' '4 2 1 0 0 1 1 1 1 5 0 1 0 2 0 3' '4 2 1 0 0 1 1 1 2 5 0 1 0 2' \
    '4 2 1 0 0 1 1 1 1 5 0 1 0' '4 2 1 0 0 1 1 1 1 9 1 8 1 7 1 6 1 5 1 4 1 3 1 2 1 1 0 0 0 1 0 2 0 3 0 4 0 5 0 6 0 7 0 8 0 9'; do
    expect 1 'not linked' write "$text"
done

table() { printf '%s' "$1" | "$tmp/parts/${2:-conic}-rows" model predict; }
for text in '' '[]' '[[1,2,3],]' '[[1,2,3]] x' '[[1,2]]' '[[1,2,3,4]]' '[[[1,2,3],4]]' '[[1,2,[3,4]]]' \
    '[[1,2,3.5]]' '[[1,2,3e1]]' '[[01,2,3]]' '[[+1,2,3]]' '[[1,2,"3"]]' '[[1,2,null]]' '[[1,2,99999999999]]' \
    '[[1,2,3],[true,2,3]]' '[[1,2,3],[2,2,false]]' '{"examples":[[1,2,3]],"other":1}' '{"input_types":["u8","u8"]}' \
    '{"input_types":["u8"],"examples":[[1,2,3]]}' '{"output_type":"u64","examples":[[1,2,3]]}' \
    '{"examples":[[1,2,3]],"examples":[[1,3,3]]}' '[{"inputs":[1,2]}]' '[{"inputs":[1,2],"output":3,"z":1}]' '[[1,2,3]'; do
    expect 1 'expected a JSON table' table "$text"
done
expect 1 'same inputs' table '[[1,2,3],[1,2,3]]'
expect 1 'at most 256 values' table '[[1,256,3]]'
expect 1 'at most 256 values' table '{"input_types":["u16","u8"],"examples":[[1,2,3]]}'
expect 1 'at most 256 values' table '[[-1,2,3],[200,2,3]]'
expect 1 'not fit its type' table '{"input_types":["i8","u8"],"examples":[[1,-2,3]]}'
expect 1 'not fit its type' table '{"output_type":"bool","examples":[[1,2,1]]}'
expect 1 'no curve' table '[[1,2,3],[1,3,4],[1,4,5]]'
expect 1 'no curve' table '[[0,0,0],[1,0,1],[2,0,0],[3,0,1]]'
for text in '[]' '[[1]]' '[[1,2,3],[1,2]]' '[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]]' '[[1,2.5]]' '{"input_types":["u8"],"examples":[[1,2,3]]}'; do
    expect 1 'one to sixteen inputs' table "$text" geometry
done
expect 1 'same inputs' table '[[1,2],[3,2],[1,2]]' geometry
expect 1 'at most 16 bits' table '[[70000,1]]' geometry
expect 1 'not fit its type' table '{"input_types":["i16"],"examples":[[40000,1]]}' geometry
expect 1 'final check cannot run' table '[[1,2,3,4,5,6]]' geometry
expect 1 'seven different outputs' table '[[0,0,1],[1,0,2],[2,0,3],[3,0,4],[4,0,5],[5,0,6],[6,0,7],[7,0,8]]' radial
awk 'BEGIN { s = 7; for (i = 0; i < 36; i++) { s = (s * 75 + 74) % 65537; printf "%s[%d,%d,%d]", i ? "," : "[", i % 6, int(i / 6), int(s / 8) % 2 } print "]" }' > "$tmp/scattered.json"
expect 1 'no rings' table "$(cat "$tmp/scattered.json")" radial

# Every row of a large table counts, since one of them may set a cutoff.
awk 'BEGIN { for (i = 0; i < 5184; i++) { x = i % 72; y = int(i / 72); z = (x - 40)^4 + (y - 26)^4
    printf "%s[%d,%d,%d]", i ? "," : "[", x, y, (z > 20736 && z <= 331776) } print "]" }' > "$tmp/frame.json"
"$tmp/parts/radial-rows" model predict < "$tmp/frame.json" > "$tmp/frame"
[ "$(sed 1q "$tmp/frame")" = '3 40 26 4 2 20736 331776 0 1 0' ]
# (6, 6) lies inside the last boundary and (7, 0) outside. A second or
# fourth power would swap them.
awk 'BEGIN { for (i = 0; i < 225; i++) { x = i % 15 - 6; y = int(i / 15) + 1; z = (x - 1)^6 + (y - 8)^6
    v = z == 0 ? 8 : z == 1 ? -3 : z <= 64 ? 20 : z <= 93312 ? 4 : -7
    printf "%s[%d,%d,%d]", i ? "," : "[", x, y, v } print "]" }' > "$tmp/sixth.json"
"$tmp/parts/radial-rows" model predict < "$tmp/sixth.json" > "$tmp/sixth"
[ "$(sed 1q "$tmp/sixth")" = '3 1 8 6 4 0 1 64 93312 8 -3 20 4 -7' ]

# A full tree, and an output at each end of the range.
awk 'BEGIN { for (i = 0; i < 256; i++) printf "%s[%d,%d]", i ? "," : "[", i, 3 * i; print "]" }' > "$tmp/full.json"
printf '%s\n' '[[true,-300,false,-2147483648],[false,20,false,5],[true,20,true,2147483647],[false,-300,true,5]]' > "$tmp/mixed.json"

# Both forms of a table give the same package.
printf '%s\n' '[[1, -2, 700], [[3, 4], 700], {"output": [-1], "inputs": [90, 90]}]' > "$tmp/a.json"
printf '%s\n' '{"output_type":"i16","examples":[{"x":[1,-2],"y":700},[[3,4],[700]],[90,90,-1]],"input_types":["u8","i8"]}' > "$tmp/b.json"
printf '%s\n' '{"output_type":"i32","examples":[[9,9,-2147483648],[9,12,5],[30,9,2147483647]]}' > "$tmp/ends.json"
examples() { sh "$here/../$1/learn.sh" --examples "$tmp/$2.json" --out "$tmp/out/$1-$2" > "$tmp/$1-$2.log"; }
for case in 'conic a' 'conic b' 'radial a' 'radial b' 'radial ends' 'radial sixth' 'geometry a' 'geometry b'; do examples $case & jobs="$jobs $!"; done
finish
for case in 'geometry full' 'geometry mixed'; do examples $case & jobs="$jobs $!"; done
finish
[ "$(grep -c '^ *return [0-9]*;$' "$tmp/out/geometry-full/src/model.mkt")" = 255 ]
has '"examples":{"rows":4,"input_types":\["bool","i16","bool"\],"output_type":"i32"},"check":{"inputs":262144' "$tmp/out/geometry-mixed/learn.json"
for family in conic radial geometry; do
    diff -r "$tmp/out/$family-a" "$tmp/out/$family-b"
    has '"examples":{"rows":3,"input_types":\["u8","i8"\],"output_type":"i16"},"check":{"inputs":65536,"contract":true' "$tmp/out/$family-a/learn.json"
    has '^    ensures x0 == 1 && x1 == -2 ==> result == 700$' "$tmp/out/$family-a/src/model.spec.mkt"
done
has '^    -2147483648$' "$tmp/out/radial-ends/src/model.mkt"

# A refused launch leaves nothing behind.
# refuse CASE STATUS TEXT FAMILY ARGUMENT...
refuse() {
    case=$1 wanted=$2 text=$3 family=$4
    shift 4
    status=0
    sh "$here/../$family/learn.sh" "$@" --out "$tmp/out/refused.$case" > "$tmp/refused.$case" 2>&1 || status=$?
    if [ "$status" -ne "$wanted" ] || [ -e "$tmp/out/refused.$case" ] || ! grep -q -e "$text" "$tmp/refused.$case"; then
        cat "$tmp/refused.$case" >&2
        echo "unexpected answer $status: $*" >&2
        return 1
    fi
}
pair() {
    case=$1 wanted=$2 text=$3 family=$4 module=$5 name=$6
    shift 6
    refuse "$case" "$wanted" "$text" "$family" "$here/cases" --item "$module::$name" --as "$module::learned_$name" "$@"
}
# Two calls cannot locate an ellipse, and its contract says so.
pair 1 1 'breaks the contract' conic shapes ellipse --probes 2 & jobs="$jobs $!"
pair 2 1 'third output' conic shapes steps & jobs="$jobs $!"
# A ring has two boundaries. The calls agree on one curve, which is wrong.
refuse 3 1 'breaks the contract' conic "$root/examples/learn-radial" --item ring::classify \
    --as ring::preview --probes 96 & jobs="$jobs $!"
pair 4 1 'accept every input' conic shapes limited & jobs="$jobs $!"
pair 5 2 'whole number' conic shapes ellipse --probes 257 & jobs="$jobs $!"
pair 6 1 'first differs from the original' conic shapes checks --compare & jobs="$jobs $!"
finish
pair 7 2 'whole number' conic shapes ellipse --probes all & jobs="$jobs $!"
pair 8 2 'exceeds' conic shapes both --probes 5 & jobs="$jobs $!"
refuse 9 1 'no curve' conic --examples "$here/cases/crossed.json" & jobs="$jobs $!"
# The usual sampler never meets this band, so it learns a constant.
pair 10 1 'breaks the contract' radial rings thin & jobs="$jobs $!"
pair 11 1 'eighth output' radial rings eight & jobs="$jobs $!"
pair 12 1 'eighth output' radial rings eight --probes all & jobs="$jobs $!"
finish
pair 13 1 'first differs from the original' radial rings checks --compare & jobs="$jobs $!"
pair 14 1 'no rings' radial rings checks --probes all & jobs="$jobs $!"
pair 15 1 'third output' radial rings target --probes 512 --probe-prior subunit & jobs="$jobs $!"
pair 16 1 '256 values each' radial rings narrow --probes 9 --probe-prior clipped & jobs="$jobs $!"
pair 17 2 'from 2 to 256, or all' radial rings target --probes 257 & jobs="$jobs $!"
pair 18 2 'from 2 to 4096' radial rings thin --probes 4097 --probe-prior subunit & jobs="$jobs $!"
finish
pair 19 2 'from 2 to 16384' radial rings thin --probes 16385 --probe-prior clipped & jobs="$jobs $!"
pair 20 2 'from 0 to 255' radial rings thin --probes 8 --probe-prior subunit --probe-shift 256,1 & jobs="$jobs $!"
pair 21 2 'exceeds' radial rings corner --probes 5 & jobs="$jobs $!"
pair 22 2 'whole number' radial rings target --probes 08 & jobs="$jobs $!"
pair 23 2 'whole number' radial rings target --probes 1 & jobs="$jobs $!"
refuse 24 1 'no rings' radial --examples "$tmp/scattered.json" & jobs="$jobs $!"
finish
pair 40 1 'first differs from the original at 77, 201' geometry trees exception --compare & jobs="$jobs $!"
pair 41 1 'no tree of depth eight' geometry trees parity --probes all & jobs="$jobs $!"
pair 42 1 'breaks the contract' geometry trees tilted --probes 5 & jobs="$jobs $!"
pair 43 2 'from 2 to 256, or all' geometry trees tilted --probes 257 & jobs="$jobs $!"
pair 44 2 'exceeds' geometry shapes both --probes 5 & jobs="$jobs $!"
pair 45 2 'usage' geometry trees tilted --probes 8 --probe-prior subunit & jobs="$jobs $!"
finish
# These stop before anything is compiled.
thin() { case=$1 wanted=$2 text=$3; shift 3; pair "$case" "$wanted" "$text" radial rings thin "$@"; }
thin 25 2 'usage' --probes 8 --probe-prior clipped --probe-shift 1,2
thin 26 2 'usage' --probes 8 --probe-prior bad
thin 27 2 'usage' --probes 8 --probe-prior clipped --probe-prior subunit
thin 28 2 'usage' --probe-prior subunit
thin 29 2 'usage' --probes 8 --probe-shift 1,2
thin 30 2 'from 0 to 255' --probes 8 --probe-prior subunit --probe-shift 1,2,3
thin 31 2 'usage' --probes 8 --probe-prior subunit --probe-shift 12
thin 32 2 'from 0 to 255' --probes 8 --probe-prior subunit --probe-shift -1,2
pair 33 2 'usage' conic shapes disk --probes 8 --probe-prior subunit
refuse 34 2 'MODULE::FUNCTION' conic --examples "$tmp/a.json" --as '../x::y'
refuse 35 2 'usage' radial --examples "$tmp/a.json" --probes 9
refuse 36 2 'usage' conic "$here/cases" --item shapes::disk
expect 2 'refusing to replace' sh "$here/../conic/learn.sh" --examples "$tmp/a.json" --out "$tmp/out/disk"
expect 2 'general, conic, radial or geometry' sh "$here/learn.sh" other --examples "$tmp/a.json" --out "$tmp/out/other"
[ -z "$(find "$tmp/out" -name '.makoto-learn*')" ]
echo "the conic, radial and geometry learners, their tables and their refusals match"
