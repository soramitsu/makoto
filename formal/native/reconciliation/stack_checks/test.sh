#!/bin/sh
# Archived measurements are optional. Use independent modeled inputs here.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/stack_checks
else
    bin=$1
fi
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}

reject() {
    reason=$1
    shift
    if "$bin" "$@" >"$dir/out" 2>"$dir/error"; then
        echo "accepted a change to $reason" >&2
        exit 1
    fi
    grep -Fxq "$reason" "$dir/error"
    test ! -s "$dir/out"
}
# Model the 35 operations in the Lean theorem with independent constant
# encodings and NOPs elsewhere. The real archive reader pins the full image.
audit=$here/..
sed -n '/^theorem sites : llvm.filter usesSP =/,/] := by rfl/p' "$audit/SpillStep.lean" |
    jq -Rs 'split("[")[1] | split("]")[0] | split(",") | map(gsub("^\\s+|\\s+$"; "")) |
        .[0:7] + [range(24) | ".nop"] + .[7:28] + [range(294) | ".nop"] + .[28:] + [".nop"]' >"$dir/ops"
awk '
    { for (i=1;i<=NF;i++) op[++n]=$i }
    END {
        if (n!=35) exit 1
        digits="0123456789abcdef"
        for (i=0;i<354;i++) {
            w=(i<7 || (i>=31 && i<52) || (i>=346 && i<353)) ? op[++k] : "d503201f"
            for (j=7;j>=1;j-=2) {
                h=index(digits,substr(w,j,1))-1
                l=index(digits,substr(w,j+1,1))-1
                printf "\\0%03o", 16*h+l
            }
        }
    }
' >"$dir/octets" <<'WORDS'
d10243ff a9036ffc a90467fa a9055ff8 a90657f6 a9074ff4 a9087bfd
f9404bea a90127e8 a9022fef a9006ffa f9400ff0 f9400bf0 f94013ec
f94017ec a9021ff0 f9400ff0 f9400bf0 f94003ef f94013eb f94007ef
f94017eb f94013eb f94017eb f94003e2 f94013ef f94007f0 f94017eb
a9487bfd a9474ff4 a94657f6 a9455ff8 a94467fa a9436ffc 910243ff
WORDS
printf '%b' "$(cat "$dir/octets")" >"$dir/words"
"$bin" inventory "$dir/words" "$dir/ops" >"$dir/report"
test "$(digest "$dir/report")" = b55d1ff2bea88836ed38c75ca6d46eb53011e2c5bf0bcf0e73dfe1729eef8db2
"$bin" operands "$dir/words" "$dir/ops" | jq -e 'length==8' >/dev/null
jq '.[31]=".ldr 10 31 136"' "$dir/ops" >"$dir/wrong"
reject 'SP operands at 31' inventory "$dir/words" "$dir/wrong"
reject 'ARM64 extent' inventory "$dir/report" "$dir/ops"

# Compare the actual generated modules byte for byte with the original
# source projection. No compiled objects from a retained build are read.
"$bin" run "$audit/DeferredStoreRun.lean" "$audit/SpillRun.lean.in" >"$dir/SpillRun.lean"
test "$(digest "$dir/SpillRun.lean")" = 5f32637f994bd7f543cad6922b3694d6083564b1fed9c13eaccb811ad7461b15
while read -r name hash; do
    "$bin" lift "$audit/Deferred$name.lean" "$name" >"$dir/Spill$name.lean"
    test "$(digest "$dir/Spill$name.lean")" = "$hash"
done <<'HASHES'
Send eb89530d6c63b7c38e622da640a07cf7d9f43cd0cfbcaac8c99335ba85ca93f8
Sequence 1cb64f098de8084fd400f935c3470dcaa321e7031e9cd865b16e5925d6413e39
Verdict 47cf9b81214faeb14f76c0b794ca4fe9d5a3b6c3514655149e2d4cd788108f67
Trace 46fe3c310af290ab94e7b930b0b5458885c9fad7f988107bed89b51e756b5fcf
Failure 05091d3ba07353a882172261c6757d2eb5f77c8429e99425385db55d0f753997
HASHES
reject 'ambiguous caller module DeferredTrace' lift "$audit/DeferredSend.lean" Trace
sed 's/Related x mem out/Related x m out/g' "$audit/DeferredStoreRun.lean" >"$dir/bad"
reject 'changed replay relation' run "$dir/bad" "$audit/SpillRun.lean.in"
for file in "$audit"/Spill*.lean "$dir"/Spill*.lean; do
    jq -Rs --arg name "$(basename "$file" .lean)" '{($name):.}' "$file"
done | jq -s add >"$dir/modules"
printf 'propext\n' >"$dir/log"
"$bin" reader "$dir/modules" "$dir/log" >"$dir/edits"
test "$(digest "$dir/edits")" = 36864ec762fe8a9d7406f3f05463bc34d4f505a3c8a21409a143fd33a6ac9dca

# Exercise both transfer directions and the untouched receipt arm.
for group in slices chain hold prior primary retest; do
    awk -v g="$group" 'BEGIN {
        c=(g=="chain" || g=="primary")
        s=(g=="hold" || g=="retest")
        if(c) print "trial,order,receipts,makoto_ns,rust_columns_ns,rust_receipts_ns,makoto_cpu_ns,rust_columns_cpu_ns,rust_receipts_cpu_ns"
        else print (s?"mix,seed,":"mix,") "trial,order,makoto_ns,rust_ns,makoto_cpu_ns,rust_cpu_ns"
        base=(g=="primary"?1000:g=="retest"?2000:g=="prior"?3000:0)
        for(i=1; i<=(c?120:240); i++) {
            t=(i-1)%120+1
            m=base+i
            if(c) print t ",MCR,1000000," m "," m+1 ",33," m+2 "," m+3 ",44"
            else print "retail," (s?"55,":"") t ",MR," m "," m+1 "," m+2 "," m+3
        }
    }' >"$dir/$group"
done
"$bin" clocks "$dir/slices" "$dir/chain" "$dir/hold" "$dir/prior" "$dir/primary" "$dir/retest" >"$dir/csv"
jq -e 'length==12 and
    (.[0][3]|split("\n")[121])=="retail,1,MR,1,2,3,4" and
    (.[2][3]|split("\n")[1])=="1,MCR,1000000,1001,1002,33,1003,1004,44" and
    (.[3][3]|split("\n")[1])=="1,MCR,1000000,2001,2002,33,2003,2004,44" and
    (.[11][3]|split("\n")[1])=="retail,1,MR,2,4,6,8"' "$dir/csv" >/dev/null

# The six substitutions and eleven local modules must reproduce the
# independent source bytes above. Keep replay plans distinct on merge.
"$bin" proof-sources "$audit" >"$dir/projected"
jq -e --slurpfile expected "$dir/modules" '.==$expected[0] and length==17' "$dir/projected" >/dev/null
mkdir -p "$dir"/deferred "$dir"/caller
catalog=$audit/proof_series/derivations.json
for stage in deferred caller; do
    jq -c --arg stage "$stage" '[.[$stage] | map_values(""),{}]' "$catalog" >"$dir/$stage/result"
done
"$bin" proof-graph "$audit" "$dir" >"$dir/graph"
jq -e 'length==64 and has("DeferredCode") and has("SpillMemory")' "$dir/graph" >/dev/null
test "$(wc -l <"$dir/ordinary" | tr -d ' ')" = 17
cmp "$dir/projected" "$dir/stack"

# Exercise the retained data reader separately from Lean. The object
# files below are opaque fixtures, never loaded as compiled modules.
mkdir -p "$dir/model/stack_checks" "$dir/model/proof_series" "$dir/prior-tree" "$dir/out-tree"
cp "$here/modules.json" "$dir/model/stack_checks/"
jq --arg hash "$(digest "$dir/words")" '.body=$hash' "$catalog" >"$dir/model/proof_series/derivations.json"
printf '{}\n' >"$dir/prior-tree/caller-report.json"
cp "$dir/prior-tree/caller-report.json" "$dir/out-tree/"
jq -r 'keys[]' "$here/modules.json" >"$dir/names"
while read -r name; do
    jq -jr --arg n "$name" '.[$n]' "$dir/stack" >"$dir/out-tree/$name.lean"
    printf 'fixture\n' >"$dir/out-tree/$name.olean"
    jq -r --arg n "$name" '.[$n] as [$ns,$names] | $names | split(" ")[] |
        "\u0027NiuePay."+$ns+"."+.+ "\u0027 does not depend on any axioms"' \
        "$here/modules.json" >"$dir/out-tree/$name.log"
done <"$dir/names"
set -- "$dir/prior-tree" "$dir/out-tree" "$dir/stack" "$dir/words" "$dir/ops"
"$bin" proof-report "$dir/model" "$@" >"$dir/linked"
"$bin" proof-summary "$dir/linked" >"$dir/counts"
printf 'Additional modules 17\nAdditional dependency reports 43\n' >"$dir/expected"
cmp "$dir/counts" "$dir/expected"
# The archive contains one extra, canonical report. Bind it separately
# from the regenerated fields, and check the entire fresh proof tree.
jq -S . "$dir/linked" >"$dir/out-tree/stack-report.json"
"$bin" archive-proof "$dir/prior-tree" "$dir/out-tree" "$dir/linked" >"$dir/count"
jq -e '.modules==17 and .reports==43 and .sites==35 and .changed_bits==1120' "$dir/count" >/dev/null
cp -R "$dir/out-tree" "$dir/rebuilt"
test "$("$bin" archive-rebuild "$dir/out-tree" "$dir/rebuilt")" = 53
printf 'x' >>"$dir/rebuilt/stack-report.json"
reject 'different proof rebuild stack-report.json' archive-rebuild "$dir/out-tree" "$dir/rebuilt"
reject 'changed data in stack-report.json' archive-proof "$dir/prior-tree" "$dir/rebuilt" "$dir/linked"
: >"$dir/rebuilt/unexpected"
reject 'different proof rebuild inventory' archive-rebuild "$dir/out-tree" "$dir/rebuilt"
reject 'stack proof inventory' archive-proof "$dir/prior-tree" "$dir/rebuilt" "$dir/linked"
test "$("$bin" archive-edit "$dir/edits" "$dir/changed" 11)" = SpillImage.log
grep -Fxq 'sorryAx' "$dir/changed"
mkdir "$dir/archive"
printf 'expected' >"$dir/archive/a file"
printf '%s  a file\n' "$(digest "$dir/archive/a file")" >"$dir/archive/SHA256SUMS"
reject 'different retained stack qualification' archive-check "$dir/archive"
reject 'different retained caller qualification' archive-caller "$dir/archive"
reject 'different retained deferred qualification' archive-deferred "$dir/archive"
"$bin" archive-identity "$dir/archive" >"$dir/identity"
jq -e '.files==1 and .fingerprint=="e9f3c9b082f7e7b98fc6d51a39a07ef9a750f6659ce0c117ca1709e8a851b2b3"' "$dir/identity" >/dev/null
printf 'changed' >"$dir/archive/a file"
reject 'archive inventory or digest mismatch' archive-check "$dir/archive"

reject 'different deferred batch' proof-report "$audit" "$@"
printf 'x' >>"$dir/out-tree/SpillImage.log"
reject 'unexpected dependencies' proof-report "$dir/model" "$@"
printf 'x' >>"$dir/out-tree/SpillMemory.lean"
reject 'changed stack source' proof-report "$dir/model" "$@"
printf 'x' >>"$dir/out-tree/caller-report.json"
reject 'changed caller proof' proof-report "$dir/model" "$@"
