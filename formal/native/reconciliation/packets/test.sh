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
        retry) matches trace 06fc352704f0c7ee52137c20342d602a7b492a3cffae62880409307d8ebfa13a ;;
        operands) matches trace 76a8634dbd315c32652f2238045e0478aafdad73c80f3c3e2652e3b84e581c28 ;;
        inner) matches trace 58ee8663a1bd1e7d7bbfd87d037f21a70103150be14d4054fb2207573b5087b8 ;;
        effects) matches trace ab91c39dc96834331d7cd417e28c5dfd24555a747c809c2ebc247f4a93b35787 ;;
        integrated) matches trace 6577fd1e1ae5fef75f0d8da2623201689d0ac31c586b3f9bd8800244b3e8800d ;;
        concrete) matches trace 48c366f7f624fec173bd4076a7a7ce8c8903b2632d0410e2f920491205ad7a17 ;;
        closure) matches trace 88aa367647c36252717865bd3ea73ca34665c39ff94dd0136fba7f690a2ff5c4 ;;
        semantics) matches trace 31a400e0489cc7a1303eee38e1ddac8d1a03fd389cfb25e94038121b440024e0 ;;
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
"$checker" inventory integrated "$plan" effects > integrated
matches integrated 60e9329e7de49894b6a1f148be05bfc7de9c9ea5e8a6c88c09a71ed021abb8b4
for edit in 's/14,56/15,56/' 's/14,446/14,447/' 's/zexecute_aarch64_instrs_float_convert_int/other/'; do
    sed "$edit" effects > wrong
    refuse inventory integrated "$plan" wrong
done
"$checker" inventory concrete "$plan" integrated scalar vector cases replay supplement > concrete
matches concrete 597be00175c654964ad068156418ceacdb649b77a3fe8ab09e14f3b2c5eb751c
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
    reject_change "$1" "$2" concrete "$plan" integrated scalar vector cases replay supplement
}
bad_trial integrated 's/zexec2572/zexec2571/'
bad_trial scalar 's/zexec0000/unknown/'
bad_trial vector 's/zexec0127/zexec0001/'
bad_trial cases 's/zexec2089/zexec2088/'
bad_trial cases 's/^\[\[[^]]*],/[/'
bad_trial cases 's/"ok"/"bad"/'
bad_trial replay '1s/^0/1/'
bad_trial supplement '$d'
"$checker" inventory closure "$plan" concrete report bank memory verdicts first last > closure
matches closure 4aebb27aebe0d499eb3c50560d55c6bb2eab39f28bd629bcb6caaa9e37ac8d8b
bad_bank() {
    reject_change "$1" "$2" closure "$plan" concrete report bank memory verdicts first last
}
bad_bank concrete 's/exec2572/exec2571/'
bad_bank report 's/[0-9][0-9]*/1/'
bad_bank bank '1s/x 0/x 1/'
bad_bank bank 's/^5147 x 1/5147 x 0/'
bad_bank memory '1s/R 23 1/R 24 1/'
bad_bank memory '1s/R 23 1/W 23 1/'
bad_bank verdicts '1s/ok/bad/'
bad_bank first '1s/W 23 3/R 23 3/'
bad_bank first '1s/R 23 0/R 23 3/'
bad_bank last '$d'
echo 'Matched eight schedules, source bindings and three 2,573-row inventories.'
