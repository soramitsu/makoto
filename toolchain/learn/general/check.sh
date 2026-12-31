#!/bin/sh
# Check the general fitters against published and independent results, then
# the launcher on functions with records, arrays and several outputs.
# check.sh [DIRECTORY_WITH_THE_SELF_HOSTED_TOOLS [--lookup [MAKOTOC LEARN_REPLAY]]]
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
MAKOTO_TOOLS=${1:-$root/target/toolchain}
export MAKOTO_TOOLS
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-general-check.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
finish() { for job in $jobs; do wait "$job"; done; jobs=''; }
jobs=''
mkdir "$tmp/parts" "$tmp/out"
LEARN_PARTS=$tmp/parts
export LEARN_PARTS
sh "$here/../plane/build.sh" "$MAKOTO_TOOLS/makoto-seed" "$tmp/parts/learn-publish" learn-publish "$tmp/publish-tests"
"$tmp/publish-tests"
sh "$here/../plane/build.sh" "$MAKOTO_TOOLS/makoto-seed" "$tmp/parts/general-lookup" general-lookup "$tmp/lookup-tests"
"$tmp/lookup-tests"
fixture=$root/examples/learn
table=$fixture/keys.json
lookup() {
    package=$1 keys=$2 output=$3
    shift 3
    sh "$here/learn.sh" "$package" --item search::binary_search --as search::lookup \
        --keys "$keys" --out "$output" "$@"
}
reject_lookup() {
    expected=$1
    shift
    rc=0
    lookup "$@" > "$tmp/stdout" 2> "$tmp/stderr" || rc=$?
    if [ "$rc" -ne "$expected" ] || [ -s "$tmp/stdout" ] || [ ! -s "$tmp/stderr" ]; then
        echo "unexpected lookup result ($rc) for $*" >&2
        cat "$tmp/stderr" >&2
        exit 1
    fi
}
lookup "$fixture" "$table" "$tmp/search" --selection static --optimize latency
for file in Kamotsu.toml src/tone.mkt src/tone.spec.mkt src/search.spec.mkt; do
    cmp "$fixture/$file" "$tmp/search/$file"
done
grep -q 'target / 1000' "$tmp/search/src/search.mkt"
jq -e '.schema == "makoto-lookup/1" and .teacher == "search::binary_search" and .target == "search::lookup"
    and .model == {"family":"guarded-rank","divisor":1000,"observations":32,
        "keys_digest":"sha256:edd507ed3c5a3e16688c31d3d549797cee3a371bf1f318fc1f7ff95166cb7c38"}
    and .validation == {"inputs":32,"direct_hits":32,"probe_keys":32,"probe_queries":34}' "$tmp/search/learn.json" >/dev/null
# Optional full front end and interpreter, built separately from the
# bootstrap package driver. Measure the same fitted body on both panels.
if [ "${2:-}" = --lookup ] && [ "$#" -gt 2 ]; then
    test "$#" = 4 || exit 2
    mkdir "$tmp/std"
    cp "$root/std/intrinsics.spec.mkt" "$tmp/std/"
    "$3" emit-core --std "$tmp/std" "$tmp/search" > "$tmp/search.core"
    "$4" --lookup "$tmp/search.core" search::binary_search "$table" search::lookup > "$tmp/cost"
    jq -e '. == {probe_keys:32, probe_queries:34, indices:[null,range(32),null],
        teacher_steps:1840, candidate_steps:1146}' "$tmp/cost" >/dev/null
    printf '%s\n' '[9,10,20,20,40]' > "$tmp/duplicates"
    "$4" --lookup "$tmp/search.core" search::binary_search "$tmp/duplicates" search::lookup > "$tmp/cost"
    jq -e '. == {probe_keys:5, probe_queries:6, indices:[null,0,1,2,4,null],
        teacher_steps:183, candidate_steps:227}' "$tmp/cost" >/dev/null
fi
cp -R "$tmp/search" "$tmp/seed"
cat "$here/../lookup/duplicates.mkt" >> "$tmp/seed/src/search.mkt"
printf '%s\n' '[12,13,26,39,52,65,78,91,104,117,130,143,156,169,182,195,208,221,234,247,260,273,286,299,312,325,338,351,364,377,390,403]' > "$tmp/keys"
lookup "$tmp/seed" "$tmp/keys" "$tmp/thirteen"
grep -q 'target / 13)' "$tmp/thirteen/src/search.mkt"
jq -e '.model.divisor == 13 and .validation.direct_hits == 32' "$tmp/thirteen/learn.json" >/dev/null
printf '[9,10,20,20,40]' > "$tmp/keys"
lookup "$fixture" "$tmp/keys" "$tmp/ties"
jq -e '.model.divisor == 10 and .model.observations == 3
    and .validation == {"inputs":5,"direct_hits":3,"probe_keys":5,"probe_queries":6}' "$tmp/ties/learn.json" >/dev/null
reject_lookup 2 "$fixture" "$table" "$tmp/ties"
grep -q 'target / 10)' "$tmp/ties/src/search.mkt"
for bad in '[' '[]' '[7,4]' '[4,4]' '[0,-1]' '[0,4294967296]'; do
    printf '%s' "$bad" > "$tmp/keys"
    reject_lookup 1 "$fixture" "$tmp/keys" "$tmp/refused"
done
printf '%1048577s' '[0]' > "$tmp/keys"
reject_lookup 1 "$fixture" "$tmp/keys" "$tmp/refused"
reject_lookup 2 "$fixture" "$table" "$tmp/refused" --max-error 0
reject_lookup 2 "$fixture" "$table" "$tmp/refused" --selection native
reject_lookup 2 "$fixture" "$table" "$tmp/refused" --expect-review ignored
reject_lookup 2 "$fixture" "$table" "$tmp/refused" --optimize size
reject_lookup 2 "$fixture" "$table" "$tmp/refused" --keys "$table"
sed 's/data\[k\] == target/true/' "$fixture/src/search.spec.mkt" > "$tmp/seed/src/search.spec.mkt"
reject_lookup 1 "$tmp/seed" "$table" "$tmp/refused"
grep -q 'sealed membership contracts' "$tmp/stderr"
sed 's/example lookup(\[0\], 0) admits/example lookup([0], 0) forbids/' "$fixture/src/search.spec.mkt" > "$tmp/seed/src/search.spec.mkt"
reject_lookup 1 "$tmp/seed" "$table" "$tmp/refused"
grep -q 'package test or example failed' "$tmp/stderr"
cp "$fixture/src/search.spec.mkt" "$tmp/seed/src/"
sed 's/return Some(mid)/return Some(lo)/' "$fixture/src/search.mkt" > "$tmp/seed/src/search.mkt"
reject_lookup 1 "$tmp/seed" "$table" "$tmp/refused"
grep -q 'lookup disagrees' "$tmp/stderr"
[ ! -e "$tmp/refused" ]
echo 'Guarded lookup fitting, exact fallback indices and publication checks passed.'
if [ "${2:-}" = --lookup ]; then exit 0; fi
# The table and teacher cases need the same checked example reader.
# Share one private build across the parallel fits, as CI already does.
if [ -z "${LEARN_EXAMPLE_TOOLS:-}" ]; then
    LEARN_EXAMPLE_TOOLS=$tmp/examples
    export LEARN_EXAMPLE_TOOLS
    sh "$root/toolchain/maintainer/learner-examples/build.sh" "$MAKOTO_TOOLS/makoto-seed" "$LEARN_EXAMPLE_TOOLS" check &
    jobs="$jobs $!"
fi
for part in link exam-input general-rows general-learn-input general-digests; do
    sh "$here/../plane/build.sh" "$MAKOTO_TOOLS/makoto-seed" "$tmp/parts/$part" "$part" & jobs="$jobs $!"
done
for mode in study study-tests; do
    sh "$here/build.sh" "$MAKOTO_TOOLS/makoto-seed" "$tmp/$mode" "$mode" & jobs="$jobs $!"
done
finish
"$tmp/study-tests"
# An independent implementation found the same models, errors, costs and
# order in each of these searches.
[ "$("$tmp/study" 0 360 | cksum)" = '4264634229 355291' ]
printf '%s\n' '[[0,0],[1,true],[200,1],[7,false],[99,1],[100,1],[3,1]]' > "$tmp/inputs.json"
printf '%s\n' '[[0,[0,3]],[70,[1,2]],[130,[2,1]],[250,[3,0]]]' > "$tmp/bands.json"
printf '%s\n' '{"input_types":["u8","u8"],"output_type":"u32","examples":[[0,0,0],[1,0,70000],[0,1,9],[255,255,17852295],[9,9,630081]]}' > "$tmp/gains.json"
printf '%s\n' '[[0,10],[1,12],[2,14]]' > "$tmp/levels.json"
awk 'BEGIN { for (i = 0; i < 256; i++) printf "%s[%d,%d]", i ? "," : "[", i, int(i / 8) % 2; print "]" }' > "$tmp/stripes.json"
# These tables and the answers for inputs outside them come from the tests of
# the first implementation.
printf '%s\n' '{"input_types":["u8","u16"],"output_type":"u16","examples":[[[0,0],[0,0]],[[1,0],[0,1]],[[0,1],[1,0]],[[1,1],[1,1]]]}' > "$tmp/swap.json"
printf '%s\n' '[[0,0],[1,0],[2,0],[3,2],[4,3],[5,5]]' > "$tmp/steps.json"
grid() {
    awk -v parity="$1" 'BEGIN {
        printf "{\"input_types\":[\"u8\",\"u8\",\"u8\"],\"output_type\":\"i8\",\"examples\":["
        for (i = 0; i < 64; i++) {
            x = int(i / 16); y = int(i / 4) % 4; z = i % 4
            a = int(x / 2); b = int(y / 2); c = int(z / 2)
            printf "%s[%d,%d,%d,%d]", i ? "," : "", x, y, z, parity ? (a + b + c) % 2 : 1 + 4 * a - 3 * b + 2 * c
        }
        print "]}"
    }'
}
grid 0 > "$tmp/sums.json"
grid 1 > "$tmp/parity.json"
# learn NAME ARGUMENT...
learn() {
    name=$1
    shift
    sh "$here/learn.sh" "$@" --out "$tmp/out/$name" > "$tmp/$name.log"
}
shade() {
    name=$1
    shift
    learn "$name" "$here/cases" --item "shades::$name" --as "shades::learned_$name" "$@"
}
shade split --compare & jobs="$jobs $!"
shade shade --samples 3000 --compare & jobs="$jobs $!"
shade turn --max-error 1 --samples 2000 & jobs="$jobs $!"
shade small --architecture tree & jobs="$jobs $!"
finish
learn gain "$here/cases" --item shades::gain --samples 500 --max-error 2 --compare & jobs="$jobs $!"
learn probed "$here/cases" --item shades::even --as shades::probed --probes 24 & jobs="$jobs $!"
learn given "$here/cases" --item shades::even --as shades::given --inputs "$tmp/inputs.json" --architecture error-tree & jobs="$jobs $!"
learn tone "$root/examples/learn" --item tone::exact --as tone::preview --max-error 1 --compare & jobs="$jobs $!"
finish
lookup "$tmp/out/tone" "$table" "$tmp/both"
cmp "$tmp/out/tone/src/tone.mkt" "$tmp/both/src/tone.mkt"
cmp "$tmp/search/src/search.mkt" "$tmp/both/src/search.mkt"
cmp "$tmp/search/learn.json" "$tmp/both/learn.json"
learn channels "$root/examples/learn-shapes" --item channels::brightest --as channels::preview --samples 1024 --compare & jobs="$jobs $!"
learn corrected "$root/examples/learn-general" --item calibration::corrected --max-error 1 & jobs="$jobs $!"
learn bands --examples "$tmp/bands.json" --as bands::cut --architecture boosted & jobs="$jobs $!"
learn gains --examples "$tmp/gains.json" --architecture affine --optimize size & jobs="$jobs $!"
learn calibration --examples "$root/examples/learn-general/calibration.json" --max-error 1 & jobs="$jobs $!"
finish
jq -e '.model.family == "affine" and .fit == {"inputs":5,"exact":3,"max_error":1,"total_error":2}
    and .rows_digest == "sha256:b29314e3bac06af4e34cbc98f4404636a128f3c1e150a6d6ebc8ac29ace308e5"
    and .labels_digest == "sha256:3fee5193200e402c89453aa23482a235e918f87b29bf08520d577b4686276e84"
    and .examples_digest == "sha256:e9dbb1bdb60200605d6d046c5911627299a1a6d64c65c78e8d82aa2ef82e4c1f"' \
    "$tmp/out/calibration/learn.json" >/dev/null
# Tables for a function that the package declares, and for a new one.
learn levels "$root/examples/learn-general" --examples "$tmp/levels.json" --as calibration::preview --architecture affine & jobs="$jobs $!"
learn stripes "$here/cases" --examples "$tmp/stripes.json" --as shades::learned_stripes & jobs="$jobs $!"
learn cut "$here/cases" --examples "$tmp/bands.json" --as shades::cut --architecture boosted & jobs="$jobs $!"
# This policy asks for more examples than usual.
mkdir "$tmp/strict"
cp -R "$here/cases/src" "$here/cases/Kamotsu.toml" "$tmp/strict/"
printf '[specification]\nnegative_examples = 3 # each\npositive_examples = 2\n' > "$tmp/strict/Kotowari.toml"
learn strict "$tmp/strict" --examples "$tmp/levels.json" --as shades::level & jobs="$jobs $!"
finish
learn swap --examples "$tmp/swap.json" --as pairs::preview --architecture affine & jobs="$jobs $!"
learn steps --examples "$tmp/steps.json" --as model::preview --architecture error-tree --max-error 1 & jobs="$jobs $!"
learn sums --examples "$tmp/sums.json" --as model::preview --architecture boosted --optimize size & jobs="$jobs $!"
finish

# The report, then all that is new in the source. One report keeps its trials.
changes() {
    echo "## $1"
    trials='s/,"trials":\[[^]]*\]//g'
    [ "$1" != bands ] || trials=''
    sed -e "$trials" -e 's/"indices":\[[^]]*\],"views":.*,"exhaustive"/"exhaustive"/' "$tmp/out/$1/learn.json"
    if [ -n "$2" ]; then
        cmp "$2/Kamotsu.toml" "$tmp/out/$1/Kamotsu.toml"
        [ ! -f "$2/Kotowari.toml" ] || cmp "$2/Kotowari.toml" "$tmp/out/$1/Kotowari.toml"
        diff -r "$2/src" "$tmp/out/$1/src" | grep '^[<>]' || true
    else cat "$tmp/out/$1/Kamotsu.toml" "$tmp/out/$1"/src/*; fi
}
{
    for name in split shade turn small gain probed given; do changes $name "$here/cases"; done
    changes tone "$root/examples/learn"
    changes channels "$root/examples/learn-shapes"
    changes corrected "$root/examples/learn-general"
    changes bands ''
    changes gains ''
    changes levels "$root/examples/learn-general"
    changes stripes "$here/cases"
    changes cut "$here/cases"
    changes strict "$tmp/strict"
    changes swap ''
    changes steps ''
    changes sums ''
} > "$tmp/results"
if [ "${PRINT_RESULTS:-0}" = 1 ]; then cat "$tmp/results"; else cmp "$tmp/results" "$here/cases/results"; fi

refused() { cat "$tmp/refused" >&2; echo "unexpected answer: $*" >&2; exit 1; }
expect() {
    wanted=$1 text=$2
    shift 2
    status=0
    "$@" > "$tmp/refused" 2>&1 || status=$?
    [ "$status" -eq "$wanted" ] && grep -q -e "$text" "$tmp/refused" || refused "$status" "$@"
}
"$MAKOTO_TOOLS/makoto-package" source "$here/cases" > "$tmp/cases"
link() { "$tmp/parts/link" "$1" "shades::$2" "shades::$3" "$tmp/parts/general-learn-input" wide < "$tmp/cases"; }
expect 1 'accept every input' link learn guarded guarded
expect 1 'more than 4,294,967,296' link learn heavy heavy
expect 1 'more than 4,294,967,296' link learn sum sum
expect 1 '16 features and 8 results' link learn nine nine
expect 1 '16 features and 8 results' link learn sequence sequence
expect 1 '16 features and 8 results' link learn missing missing
expect 1 'same features and results' link learn split learned_shade
expect 1 'needs an ensures' link learn stripes bare
[ "$(link known split learned_split)" = yes ]
[ "$(link known split fresh)" = no ]
[ "$(link route shade learned_shade)" = yes ]
[ "$(link route sequence sequence)" = dynamic ]
[ "$(link types shade shade)" = 'bool,u8,u8>u16,bool' ]
expect 1 'accept every input' link types guarded guarded
expect 1 'needs an ensures' link types bare bare
printf '%s\n' 0 '0 0 0' '9 1 9' > "$tmp/promised"
contract() { "$tmp/parts/link" contract "shades::$1" "shades::$2" "$tmp/promised" wide "$3" < "$tmp/cases"; }
expect 1 'needs an ensures clause in its specification' contract bare new 0
expect 2 usage contract stripes new x
expect 1 'not linked' contract split new 1
# A formula keeps its bounds. A result that can be anything promises what
# the model predicts.
printf '%s\n' 0 '0 0' '9 1' > "$tmp/promised"
contract stripes new 1 > "$tmp/formula"
sed 1q "$tmp/formula" | grep -qx bounded-formula
grep -qx '    ensures result <= ((a / 8) % 2) + 1' "$tmp/formula"
printf '%s\n' 4 '0 0' '9 1' > "$tmp/promised"
contract spike new 255 > "$tmp/loose"
sed 1q "$tmp/loose" | grep -qx observations
grep -qx '    ensures a == 0 ==> result == 4;' "$tmp/loose"
grep -qx 'example new(0) admits 4;' "$tmp/loose"
grep -qx 'example new(0) forbids 0;' "$tmp/loose"
several() { "$tmp/parts/link" contract shades::spike shades::new "$tmp/promised" wide "$@" < "$tmp/cases" > "$tmp/several"; }
expect 1 'more examples than there are' several 1 1 3
expect 1 'cannot forbid one' several 255 1 2
several 255 2 1
[ "$(grep -c ' admits ' "$tmp/several")" = 2 ] && [ "$(grep -c ' forbids ' "$tmp/several")" = 1 ]
expect 2 usage several 1 0 1
expect 2 usage several 1 2

# A model that does not match its own description is never written.
{ cat "$here/cases/src/shades.mkt"; printf '\n#spec shades\n'; cat "$here/cases/src/shades.spec.mkt"; } > "$tmp/module"
write() {
    printf '%s\n' "$2" > "$tmp/model"
    "$tmp/parts/link" write "shades::$1" "shades::learned_$1" "$tmp/model" wide < "$tmp/module"
}
write stripes '5 1 64 0 0 1' > "$tmp/written"
grep -qx '    vt = ((vt as u64) / 64u64) as i64;' "$tmp/written"
for d in 256 65535; do
    write spike "5 1 $d 0 0 1" > "$tmp/written"
    grep -Fqx "    (a / $d) as u8" "$tmp/written"
done
for m in '255 0 0 1' '65536 0 0 1' '256 0 1 1' '256 0 0 2'; do
    write spike "5 1 $m" > "$tmp/written"
    grep -Fqx '    let vx0 = a as i64;' "$tmp/written"
done
write split "$(printf '1 3\n8 1 1 9 0 0 0 1')" > "$tmp/written"
grep -qx '    let v0t = 3i64;' "$tmp/written"
for text in '' 1 '1 2 3' '1 x' '1  2' '1 9223372036854775808' '5 2 64 0 0 1' '5 1 0 0 0 1' '5 1 1 0 0' '5 1 1 1 0 1 2 0' \
    '5 1 1 9 0 1' '6 1 1 1 0 1 0 0' '6 1 1 0 0 1' '7 1 1 0' '7 1 1 0 1 5 0 1' '7 1 0 0 0 1' '8 1 2 5 0 1 0 2' '8 1 1 5 0 1' \
    '8 1 1 5 0 1 0 2 0 3' '8 2 1 5 0 1 0 2' '9 1' '4 1 0 0 1' '5 1 1 0 0 9223372036854775807'; do
    expect 1 'not linked' write stripes "$text"
done
expect 1 'not linked' write split '1 3'
expect 1 'not linked' write stripes "$(printf '1 3\n1 4')"

# final NAME ORIGINAL LEARNED: build the final check of a learned package.
final() {
    "$MAKOTO_TOOLS/makoto-package" source "$tmp/out/$1" > "$tmp/$1.source"
    "$tmp/parts/link" check "$2" "$3" "$tmp/parts/exam-input" wide < "$tmp/$1.source" > "$tmp/$1.in"
    "$MAKOTO_TOOLS/makoto-checked" < "$tmp/$1.in" > "$tmp/$1.c"
    "${CC:-cc}" -std=c11 -O2 -fwrapv -fno-strict-aliasing "$tmp/$1.c" -o "$tmp/$1.exam"
}
final levels calibration::corrected calibration::preview & jobs="$jobs $!"
final swap pairs::preview pairs::preview & jobs="$jobs $!"
final steps model::preview model::preview & jobs="$jobs $!"
final sums model::preview model::preview & jobs="$jobs $!"
finish
printf '%s\n' '23 500 500 23' | "$tmp/swap.exam" rows 0 > /dev/null
printf '%s\n' '3 1' '4 4' '255 4' | "$tmp/steps.exam" rows 0 > /dev/null
printf '%s\n' '255 2 0 2' '0 255 0 -2' '2 0 4 7' | "$tmp/sums.exam" rows 0 > /dev/null
# This function is one off on half of the inputs, which its contract allows.
exam() { printf '%s\n' "$1" | "$tmp/levels.exam" "$2" "$3"; }
[ "$(exam '0 10' rows 0)" = '"check":{"inputs":256,"contract":true,"compared":false}' ]
exam "$(printf '0 10\n32 75')" rows 1 > /dev/null
expect 1 'misses a row' exam "$(printf '0 10\n32 75')" rows 0
[ "$(exam '0 10' both 1)" = '"check":{"inputs":256,"contract":true,"compared":true,"exact":128,"max_error":1,"total_error":128}' ]
expect 1 'differs from the original at 32$' exam '0 10' both 0

table() { printf '%s' "$1" | "$tmp/parts/general-rows" lines predict ${2:+"$2"}; }
for text in '[]' '[[1]]' '[[1,[2,3]],[2,[2]]]' '[[1,[]]]' '[[1,[1,2,3,4,5,6,7,8,9]]]' '[[1,[2]],[1,2,3]]' '[[1,2.5]]'; do
    expect 1 'one to eight outputs' table "$text"
done
expect 1 'same inputs' table '[[1,2],[3,2],[1,2]]'
expect 1 'unsigned type' table '[[1,[2,-1]]]'
expect 1 'unsigned type' table '[[1,[true,false]]]'
expect 1 'not fit its type' table '{"output_type":"u8","examples":[[1,[2,300]]]}'
expect 1 'final check cannot run' table '[[70000,1,1]]'
[ "$(table '[[-70000,[4294967295,1]],[[5],[0,2]]]')" = "$(printf '%s\n' '-70000 4294967295 1' '5 0 2')" ]
# An existing function decides the types. The table may not contradict them.
[ "$(table '[[-4,[1,300]],[5,[0,0]]]' 'i16>u8,u16')" = "$(printf '%s\n' '-4 1 300' '5 0 0')" ]
[ "$(table '{"input_types":["u8"],"output_type":"i32","examples":[[true,7]]}' 'bool>i32' 2>&1 || true)" = 'learn: a value or type of the table does not match the function' ]
[ "$(table '{"input_types":["bool"],"output_type":"i32","examples":[[true,7]]}' 'bool>i32')" = '1 7' ]
for text in '[[256,1]]' '[[false,1]]' '[[1,true]]' '[[1,-1]]' '[[1,65536]]' '{"output_type":"u8","examples":[[1,1]]}' '{"input_types":["u16"],"examples":[[1,1]]}'; do
    expect 1 'does not match the function' table "$text" 'u8>u16'
done
expect 1 'does not match the function' table '[[1,[1,300]]]' 'u8>u16,u8'
expect 1 'as many inputs and outputs' table '[[1,2,3]]' 'u8>u16'
expect 1 'as many inputs and outputs' table '[[1,2]]' 'u8,u8>u16'
expect 1 'as many inputs and outputs' table '[[1,[2,3]]]' 'u8>u16'
expect 1 'same inputs' table '[[1,2],[1,2]]' 'u8>u16'
rows() { printf '%s' "$1" | "$tmp/parts/general-rows" inputs inputs; }
[ "$(rows ' [[1,true],[ -5 ,0]] ')" = "$(printf '%s\n' '1 1' '-5 0')" ]
for text in '' '[]' '[1,2]' '[[1],[1,2]]' '[[]]' '[[1],]' '[[1]] x' '[[1.5]]' '[[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]]'; do
    expect 1 'array with at most 65,536 rows' rows "$text"
done

# A refused launch leaves nothing behind.
# refuse CASE STATUS TEXT ARGUMENT...
refuse() {
    case=$1 wanted=$2 text=$3
    shift 3
    status=0
    sh "$here/learn.sh" "$@" --out "$tmp/out/refused.$case" > "$tmp/refused.$case" 2>&1 || status=$?
    if [ "$status" -ne "$wanted" ] || [ -e "$tmp/out/refused.$case" ] || ! grep -q -e "$text" "$tmp/refused.$case"; then
        cat "$tmp/refused.$case" >&2
        echo "unexpected answer $status: $*" >&2
        return 1
    fi
}
turned() { case=$1 wanted=$2 text=$3 name=$4; shift 4; refuse "$case" "$wanted" "$text" "$here/cases" --item "shades::$name" --as "shades::learned_$name" "$@"; }
printf '[[1],[2],[1]]' > "$tmp/twice.json"
printf '[[1],[256]]' > "$tmp/outside.json"
turned 1 1 'No\|no model for output 0 stays within --max-error 0 on 256 inputs. The closest one has an error of 1' stripes --architecture affine & jobs="$jobs $!"
# The sample misses the one input that matters, and the contract knows it.
turned 2 1 'breaks the contract' spike --samples 50 --architecture constant & jobs="$jobs $!"
turned 3 1 'more than 65,536 different inputs' shade & jobs="$jobs $!"
turned 4 2 'one u16 input and one u8 output' stripes --architecture scale & jobs="$jobs $!"
finish
turned 5 1 'same inputs' stripes --inputs "$tmp/twice.json" & jobs="$jobs $!"
turned 6 1 'outside the range' stripes --inputs "$tmp/outside.json" & jobs="$jobs $!"
turned 7 2 'exceeds the number of inputs' stripes --samples 10 --probes 12 & jobs="$jobs $!"
turned 8 2 'from 2 to 65,536' stripes --samples 65537 & jobs="$jobs $!"
finish
printf '[[0,1],[1,1]]' > "$tmp/flat.json"
refuse 9 1 'breaks the contract' "$root/examples/learn-general" --examples "$tmp/flat.json" --as calibration::preview & jobs="$jobs $!"
refuse 11 1 'no model for output 0' --examples "$tmp/parity.json" --architecture boosted --optimize size & jobs="$jobs $!"
refuse 10 1 'as many inputs and outputs' "$here/cases" --examples "$tmp/bands.json" --as shades::even & jobs="$jobs $!"
finish
# These stop before anything is compiled.
turned 20 2 'architecture is auto' stripes --architecture forest
turned 21 2 'optimize is latency' stripes --optimize speed
turned 22 2 'usage' stripes --samples 9 --inputs "$tmp/twice.json"
turned 23 2 'cannot read' stripes --inputs "$tmp/none.json"
turned 24 2 'from 2 to 65,536' stripes --samples few
turned 25 2 'from 2 to 256' stripes --probes 0
turned 26 2 'usage' stripes --probe-prior subunit
refuse 27 1 'already exists' "$here/cases" --item shades::even
refuse 28 2 'usage' --examples "$tmp/bands.json" --samples 9
refuse 29 2 'usage' "$here/cases" --as shades::fresh
refuse 30 2 'usage' "$here/cases" --examples "$tmp/bands.json"
mkdir "$tmp/pinned"
cp -R "$here/cases/src" "$here/cases/Kamotsu.toml" "$tmp/pinned/"
: > "$tmp/pinned/Kamotsu.sources.lock"
refuse 32 1 'pinned sources' "$tmp/pinned" --item shades::even
refuse 31 1 'no src/bands.mkt' "$here/cases" --examples "$tmp/bands.json" --as bands::cut
refuse 33 2 'MODULE::FUNCTION' --examples "$tmp/bands.json" --as 'model::predict
extra'
refuse 34 2 'MODULE::FUNCTION' "$here/cases" --item 'shades::even::other'
refuse 35 2 'MODULE::FUNCTION' --examples "$tmp/bands.json" --as '1model::predict'
expect 2 'refusing to replace' sh "$here/learn.sh" --examples "$tmp/bands.json" --out "$tmp/out/split"
expect 2 'usage: general/learn.sh' sh "$here/learn.sh"
expect 2 'usage' sh "$here/../conic/learn.sh" --examples "$tmp/bands.json" --architecture tree --out "$tmp/out/other"
[ -z "$(find "$tmp/out" -name '.makoto-learn*')" ]
echo "the general learner, its tables and its refusals match"
