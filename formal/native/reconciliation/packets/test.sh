#!/bin/sh
# Golden hashes from independent packet drivers. No execution of saved tools.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/packets.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    checker=$tmp/target/debug/packets
else
    checker=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
plan="$here/manifest.json"
matches() {
    test "$(shasum -a 256 "$1" | cut -d' ' -f1)" = "$2"
}
refuse() {
    if "$checker" "$@" > out 2> err || [ -s out ]; then
        echo "unexpected output for $*" >&2
        exit 1
    fi
    grep -q 'invalid packet' err
}

# Capture all parent pins and both single-worker and parallel argument lists.
jq '((keys + ["arm","base","work","s1"]) | map({key:.,value:("/job dir/"+.)})
     | from_entries) + {jobs:1}' "$plan" > paths
for stage in retry operands inner effects integrated concrete closure semantics; do
    jq --argjson jobs "$(jq ".[\"$stage\"].jobs" "$plan")" \
        '. + {jobs:$jobs,records:"/job dir/records"}' paths > parallel
    "$checker" parents "$stage" "$plan" > trace
    for bindings in paths parallel; do
        "$checker" schedule "$stage" "$plan" "$here/$stage.json" "$bindings" >> trace
    done
    # Check each stage independently so a recipe edit can be reviewed in isolation.
    case "$stage" in
        retry) matches trace e393754581842b1479c622d574c066b414d8c5bb4dddecc26c739943af9b59bd ;;
        operands) matches trace b35d8f06f353ff3f83f9114aed919f75f9efc17324399b67680b7447c081bdb0 ;;
        inner) matches trace 86c30b100889452664179f33974c37a031eb2c185b3de407c1a3f3627ac8a559 ;;
        effects) matches trace 1d55223e798c32b3f9aa3e08748328fb6458cd999f9006b3cea13788cb77463e ;;
        integrated) matches trace 8a0db0f16681d2838b01244af84f4fec688ee828f0b6d153b4059286014e43c9 ;;
        concrete) matches trace bd91bdfc477fa91ab51061937504b3b55581f4fb14c5c2be72568ac9322a052c ;;
        closure) matches trace 8c867fdf9bff61eaffc31293ecbb879c862c1e7cf6526306e7b16918217b4b9a ;;
        semantics) matches trace f2f2e0811e524df97107b6d28d10e0f84d5f41b6220608d0eeebdffadc5f115a ;;
        *) exit 1 ;;
    esac
    jq '.[0] |= .[1:]' "$here/$stage.json" > short
    refuse schedule "$stage" "$plan" short paths
done
jq '.jobs=3' paths > excess
refuse schedule retry "$plan" "$here/retry.json" excess
refuse parents unknown "$plan"

printf 'earlier\n' > saved
task=docs/native-proof-tasks.md
jq -n --arg pin "$(shasum -a 256 saved | cut -d' ' -f1)" --arg task "$task" \
    '{base_commit:"abc",source_files:{b:"old",($task):$pin,a:"pinned"}}' > prior
jq --arg task "$task" '.source_files += {($task):"new",c:"added"}' prior > current
"$checker" sources retry "$plan" prior current saved | grep -q '3 parent sources.*1 additional'
for edit in 'del(.source_files.a)' '.source_files.b="bad"' '.base_commit="xyz"'; do
    jq "$edit" current > wrong
    refuse sources retry "$plan" prior wrong saved
done
refuse sources retry "$plan" prior current current
refuse sources closure "$plan" prior current saved
refuse sources semantics "$plan" prior current saved

# Full populations with reversed CSV order, a quoted multiline field,
# sorted log order, two outcomes per case, and the three write suppressions.
awk '
function name(i) { return sprintf("exec%04d",i) }
function sym(i) { return i==2090 ? "zexecute_aarch64_instrs_float_convert_int" : "z" name(i) }
function tag(i,m) { return ((i+m)%2==0 ? "ok" : "stop") }
function independent(i,k,n,file) { print k, i+1, i+3, "f g", tag(i,int(k/n)) > file }
BEGIN {
    print "family_packet,sail_source,sail_function,generated_c_function,inner_decoders,call_sites,sail_arguments,c_positions,gated_sites,graph_index,graph_nodes,graph_actions,graph_branches" > "effects"
    for (i=2572; i>=0; i--) {
        kind=(i<=2090 ? "projection only" : "sample")
        calls=(i==2090 ? 56 : (i ? 4 : 446))
        printf "%s,\"a,\"\"quoted\"\"\nfile\",%s,%s,14,%d,448,448,3,4,5,6,7\n",kind,name(i),sym(i),calls > "effects"
    }
    for (i=0; i<127; i++) printf "%s\"%s\":[]",(i?",":"{"),sym(i) > "scalar"
    print "}" > "scalar"
    for (i=127; i<301; i++) printf "%s\"%s\"",(i==127?"[":","),sym(i) > "vector"
    print "]" > "vector"
    for (m=1; m>=0; m--) for (i=2089; i>=0; i--)
        printf "%s[\"%s\",%d,\"v\",%d,1,0,\"%s\"]",(m==1&&i==2089?"[":","),sym(i),m,m+i,tag(i,m) > "cases"
    print "]" > "cases"
    for (i=0; i<4180; i++) independent(i%2090,i,2090,"replay")
    for (i=0; i<6; i++) print "extra" > "replay"
    for (i=0; i<966; i++) independent(2090+(i+1)%483,i,483,"supplement")
    for (i=0; i<5152; i++) {
        k=i%2573
        print i,"x",(i>=5146?i%2:0),name(k),"reg x reg y" > "bank"
        print i,i+4,"f g h",tag(k,int(i/2573)) > "verdicts"
        n=(i==0 ? 16 : (i<3 ? 32 : 0))
        now=i " " n
        prev=i " " (n*2)
        for (j=0; j<n; j++) { now=now " R 23 1"; prev=prev " R 23 0" }
        for (j=0; j<n; j++) prev=prev " W 23 3"
        if (i==4) prev=now="4 2 R 7 4 W 8 5"
        print now > "memory"
        if (i<4180) print prev > "first"
        else if (i<5146) print prev > "last"
    }
    for (j=0; j<8; j++) print "tail" > "verdicts"
    printf "{\"comparisons\":%d}\n",5152*1391 > "report"
}'
"$checker" inventory integrated "$plan" effects > integrated.json
matches integrated.json 60e9329e7de49894b6a1f148be05bfc7de9c9ea5e8a6c88c09a71ed021abb8b4
for edit in 's/14,56/15,56/' 's/14,446/14,447/' 's/zexecute_aarch64_instrs_float_convert_int/other/'; do
    sed "$edit" effects > wrong
    refuse inventory integrated "$plan" wrong
done
"$checker" inventory concrete "$plan" integrated.json scalar vector cases replay supplement > concrete.json
matches concrete.json 597be00175c654964ad068156418ceacdb649b77a3fe8ab09e14f3b2c5eb751c
reject_change() {
    file=$1
    edit=$2
    shift 2
    mv "$file" before
    sed "$edit" before > "$file"
    refuse inventory "$@"
    mv before "$file"
}
bad_trial() {
    reject_change "$1" "$2" concrete "$plan" integrated.json scalar vector cases replay supplement
}
bad_trial integrated.json 's/zexec2572/zexec2571/'
bad_trial scalar 's/zexec0000/unknown/'
bad_trial vector 's/zexec0127/zexec0001/'
bad_trial cases 's/zexec2089/zexec2088/'
bad_trial cases 's/^\[\[[^]]*],/[/'
bad_trial cases 's/"ok"/"bad"/'
bad_trial replay '1s/^0/1/'
bad_trial supplement "\$d"
"$checker" inventory closure "$plan" concrete.json report bank memory verdicts first last > closure.json
matches closure.json 4aebb27aebe0d499eb3c50560d55c6bb2eab39f28bd629bcb6caaa9e37ac8d8b
bad_bank() {
    reject_change "$1" "$2" closure "$plan" concrete.json report bank memory verdicts first last
}
bad_bank concrete.json 's/exec2572/exec2571/'
bad_bank report 's/[0-9][0-9]*/1/'
bad_bank bank '1s/x 0/x 1/'
bad_bank bank 's/^5147 x 1/5147 x 0/'
bad_bank memory '1s/R 23 1/R 24 1/'
bad_bank memory '1s/R 23 1/W 23 1/'
bad_bank verdicts '1s/ok/bad/'
bad_bank first '1s/W 23 3/R 23 3/'
bad_bank first '1s/R 23 0/R 23 3/'
bad_bank last "\$d"
echo 'Matched eight schedules, source bindings and three 2,573-row inventories.'
