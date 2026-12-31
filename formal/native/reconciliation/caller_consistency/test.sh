#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/caller_consistency
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
# Generate all 24 CSVs in the original harness schemas. Every timing
# block gets distinct counters, including repeated slices of one mix.
id=0
for control in delta difference; do
    for study in arm/validation arm/retest chains; do
        base=campaign/$study/study/comparisons/$control
        for trial in first repeat; do
            for chain in 0 1; do
                id=$((id+1))
                target=$base/$trial
                if [ "$chain" = 1 ]; then target=$base/chain/$trial; fi
                mkdir -p "$target"
                awk -v c="$chain" -v k="$id" 'BEGIN {
                    if (c)
                        print "trial,order,receipts,makoto_ns,rust_columns_ns,rust_receipts_ns,makoto_cpu_ns,rust_columns_cpu_ns,rust_receipts_cpu_ns"
                    else
                        print "mix,trial,order,makoto_ns,rust_ns,makoto_cpu_ns,rust_cpu_ns"
                    split("retail balanced payment95 maintenance95 carry mismatch overflow", names, " ")
                    n=split(c?"MCR CRM RMC MRC RCM CMR":"MR RM RM MR", seq, " ")
                    for (g=1; g<=(c?1:7); g++) {
                        for (i=1; i<=120; i++) {
                            m=500+k*100+g
                            r=m+(i<=(k*17+g*11)%121?2:-1)
                            mc=(i%4==0?int(m/3):m)
                            rc=mc+(i<=(k*13+g*19)%121?3:-2)
                            order=seq[1+(i-1)%n]
                            if(c) printf "%d,%s,1000000,%d,%d,33,%d,%d,44\n", i,order,m,r,mc,rc
                            else printf "%s,%d,%s,%d,%d,%d,%d\n", names[g],i,order,m,r,mc,rc
                        }
                    }
                }' >"$target/trials.csv"
            done
        done
    done
done
# Byte-level reference captured from the independent Python reader.
"$bin" --archive campaign >output
hash=$(shasum -a 256 output | cut -d' ' -f1)
test "$hash" = b6ca2c7b3bb4011600db8892785feafbd77b8fa0d8db2032ac03eb16d7c52721
refuse() {
    rc=0
    "$bin" "$1" "$2" >output 2>errors || rc=$?
    test "$rc" = 1
    test ! -s output
    grep -Fq "$3" errors
}
base=campaign/chains/study/comparisons/delta
slices=$base/first/trials.csv
chain=$base/chain/first/trials.csv
"$bin" --chain "$chain" >output
jq -e '.chain | length == 120' output >/dev/null
"$bin" --slices "$slices" >output
jq -e 'length == 7 and .retail[0] == [1401,1403,1401,1404]' output >/dev/null
sed '2s/retail,1,MR,/retail,1,RM,/' "$slices" >changed
refuse --slices changed 'wrong trial order'
sed '2s/retail,/balanced,/' "$slices" >changed
refuse --slices changed 'wrong distribution'
sed '2s/1000000/999999/' "$chain" >changed
refuse --chain changed 'wrong chained length'
sed '2s/1000000,/1000000,-/' "$chain" >changed
refuse --chain changed 'bad duration'
sed '2d' "$chain" >changed
refuse --chain changed 'wrong trial count'
cp "$chain" "$base/chain/repeat/trials.csv"
refuse --archive campaign 'repeated timing block'
# Half the pairs win. Their median is above one but the gate is strict.
jq -nc '[range(120) | if . < 60 then [10,12,10,10] else [10,9,10,10] end]' >block
"$bin" --summary block >output
jq -e '.wall == {wins:60,rust_over_makoto:1.05,passed:false} and (.cpu.passed|not)' output >/dev/null
# A ratio above one can round to exactly 1.0 at the display boundary.
echo '[[9007199254740992,9007199254740993,1,1]]' >block
"$bin" --summary block >output
jq -e '.wall.passed and .wall.rust_over_makoto == 1 and .over_twice_cpu == 1' output >/dev/null
echo 'Matched the 11,520-pair reference, both strict gates and six altered inputs.'
# The benchmark holdouts may interleave rows from different seeds.
# Ignore the third arm when comparing blocks and compare numbers after
# canonicalization, even if an earlier set of clocks has new labels.
"$bin" --trials "$chain" >trials
jq -e 'length==1 and .[0][0:2]==["chain",null] and (.[0][2]|length)==120' trials >/dev/null
"$bin" --trials "$slices" >trials
jq -e 'length==7 and .[0][0:2]==["retail",null] and .[0][2][0]==[1401,1403,1401,1404]' trials >/dev/null
awk 'BEGIN {
    print "mix,seed,makoto_ns,rust_ns,makoto_cpu_ns,rust_cpu_ns"
    for(i=1; i<=120; i++) {
        print "\"a,b\",first," i ",2,3,4"
        print "\"a,b\",repeat,+" i ",2,3,4_0"
    }
}' >seeds
"$bin" --trials seeds >trials
jq -e 'length==2 and .[0][0:2]==["a,b","first"] and .[1][0:2]==["a,b","repeat"] and
    .[0][2][119]==[120,2,3,4] and .[1][2][119]==[120,2,3,40]' trials >/dev/null
sed 's/4_0$/004/' seeds >identical
refuse --trials identical 'incomplete or repeated clocks'
sed '2d' seeds >short
refuse --trials short 'incomplete or repeated clocks'
sed 's/4_0$/4__0/' seeds >malformed
refuse --trials malformed 'invalid trial data'

# Exercise overlapping summaries on a compact model of the 218 comparison
# blocks. The primary contributes one block, even when a study has no seeds.
# Keep missed-case labels distinct from the interval diagnostic.
jq -cnS '
    def gate($size):
      {wall:{missed:["case-5"],passed:($size-1),interval_above_one:$size},
       cpu:{missed:[],passed:$size,interval_above_one:0},over_twice_cpu:$size,cases:$size,pairs:($size*120)};
    def record($size): {cpu:"test",streams:{},controls:{delta:gate($size), difference:gate($size)}};
    def blocks($size):
      [range(2) | range($size) as $i | ["case-\($i)",[],
       {over_twice_cpu:1,wall:{passed:($i!=5)},cpu:{passed:true}}]];
    {history:{primary_manifest:"test","arm/validation":record(31),"arm/retest":record(31),chains:record(16)},
     streams:[{},{},{},{}],cases:(blocks(31)+blocks(31)+blocks(16)+blocks(31))}' > model
jq -c '{full:.history["arm/retest"],estimates:[.cases[] |
        [.[0],{wall:{order_adjusted:1.2,interval95:[1.1,1.3]},cpu:{order_adjusted:1,interval95:[0.8,1.2]}}]]}' \
    model > diagnostic
"$bin" --timing model diagnostic > output
jq -e '.blocks==219 and .pairs==26280 and .comparison_pairs==26160 and .new_pairs==7440 and
       .common.delta.wall=={missed_at_least_once:["case-5"],passed_every_time:15} and
       .full.difference.wall.passed_every_time==30 and (.full.delta.studies|length)==3 and
       (.cases.difference["case-17"]|length)==3 and (.cases.delta["case-5"]|length)==4' output >/dev/null
for edit in '.full.cpu="changed"' '.full.streams={x:"new"}' '.full.controls.delta.cpu.passed=0' \
            '.estimates[1][0]="different"' '.estimates[0][1].wall.interval95=[1,1]' \
            'del(.estimates[-1])'; do
    jq "$edit" diagnostic > invalid
    if "$bin" --timing model invalid >output 2>errors || [ -s output ]; then exit 1; fi
done
mkdir -p full/study full/hold-delta full/hold-difference
for k in study hold-delta hold-difference; do
    : >"full/$k.md"
    : >"full/$k.json"
done
: >full/host-before.log
: >full/host-after.log
"$bin" --inventory full >/dev/null
: >full/extra
refuse --inventory full 'unexpected full study inventory'
mv full/extra full/study/samples
ln -s ../study/samples full/hold-delta/trials.csv
refuse --inventory full 'indirect timing input'
echo 'Checked the four-study comparison and rejected six changed observations and two inventory edits.'


# The benchmark rounds each observation before finding the median.
# The independent reader deliberately compares the exact quotient.
awk 'BEGIN {
    printf "["
    for (i=0; i<120; i++) {
        if (i) printf ","
        printf "[9007199254740992,9007199254740993,1,1]"
    }
    print "]"
}' >block
"$bin" --summary block >exact
"$bin" --rounded-summary block >rounded
jq -e '.wall.passed and .wall.wins==120 and .wall.rust_over_makoto==1' exact >/dev/null
jq -e '(.wall.passed|not) and .wall.wins==120 and .wall.rust_over_makoto==1' rounded >/dev/null
refuse --rounded-summary trials 'invalid trial data'

# Prefixes admit only named files and their parent directories.
mkdir -p prefix/study/first
printf '{}\n' >prefix/scope.json
printf '{}\n' >prefix/study/first/manifest.json
printf '{"files":["scope.json","study/first/manifest.json"],"declaration":"{}\\n"}' >plan
"$bin" --study-prefix prefix plan >/dev/null
refuse_prefix() {
    rc=0
    "$bin" --study-prefix prefix plan >output 2>errors || rc=$?
    test "$rc" = 1
    test ! -s output
    grep -Fq "$1" errors
}
mkdir prefix/empty
refuse_prefix 'timing files disagree'
rmdir prefix/empty
ln -s study prefix/link
refuse_prefix 'indirect timing input'
rm prefix/link
printf ' ' >>prefix/study/first/manifest.json
refuse_prefix 'noncanonical timing manifest'
printf ' ' >>prefix/scope.json
refuse_prefix 'changed timing declaration'

for control in delta difference; do
    mkdir -p "pair/hold-$control"
    folder=pair/study/comparisons/$control
    for path in "pair/study/edges/$control" "$folder/first" "$folder/repeat" "$folder/chain" \
        "$folder/chain/first" "$folder/chain/repeat"; do
        mkdir -p "$path"
        printf '{\n  "files": {}\n}\n' >"$path/manifest.json"
    done
done
"$bin" --study-inventory pair >/dev/null
: >pair/study/extra
refuse --study-inventory pair 'missing or extra study files'
echo 'Checked the original rounding order, both timing inventories and six changed inputs.'
