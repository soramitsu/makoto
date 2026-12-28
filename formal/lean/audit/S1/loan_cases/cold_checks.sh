# Sourced by check.sh. Compare the complete traced audit to the original
# renderer, including its independent dependency lists.
"$exe" traced "$here/trace.json" "$here/Audit.lean.in" > trace
"$exe" walk "$here/trace.json" "$here/Trace.lean.in" >> trace
matches trace 91005adf94fd7a14949158dab5954160b27eebe03d44112bcf9d6d3ccaa3e6e7
jq 'del(.dependencies[0].need[1])' "$here/trace.json" > bad
reject walk bad "$here/Trace.lean.in"

# Synthetic 401-parent ledger and seven independently sealed additions.
jq -nS '
    def names($from;$to): [range($from;$to)|"M"+tostring];
    def sources: map({key:.,value:("0"*64)})|from_entries;
    def logs: map({key:.,value:[]})|from_entries;
    names(0;401) as $prior | names(0;516) as $all |
    (names(1;401)+names(405;464)+names(473;516)) as $frame |
    {machine:[401,422],weights:[422,435],vacancy:[435,440],inner:[440,447],
     traced:[447,459],ordered:[459,464],frame:[464,473]} |
    with_entries(.value as [$a,$b] | names($a;$b) as $new |
      .value=(if .key=="machine" then
           {inputs:{prior:($prior|sources),extension:($new|sources)},outputs:{replay:($new|logs)}}
        elif .key=="frame" then
           {inputs:{prior:($frame|sources),modules:($new|sources)},reports:($new|logs)}
        else {inputs:{prior:($prior|sources),extension:($new|sources)},replay:($new|logs)} end)) |
    . + {parent:{inputs:($prior|sources),reports:($prior|logs)},
         observed:{inputs:($all|sources),reports:($all|logs)},
         reference:{inputs:($all|sources),reports:(names(401;473)|logs)},
         generated:{sources:($all|sources),machine:.machine.inputs,frame:.frame.inputs}}' > fixtures
set -- frame inner machine ordered traced vacancy weights
for key in "$@" parent observed reference generated; do
    jq -S --arg name "$key" '.[$name]' fixtures > "$key"
done
shasum -a 256 "$@" parent | jq -Rs '
    split("\n") | map(select(length>0)|{key:.[66:],value:.[0:64]}) | from_entries |
    {parent:.parent,incremental:del(.parent)}' > cold
"$exe" cold cold generated "$@" > joined
jq -e --slurpfile reference reference '.==$reference[0].reports' joined > /dev/null
"$exe" cold_record cold reference observed parent > report
jq -e --slurpfile expected observed --slurpfile plan cold '.==($expected[0]+$plan[0])' report > /dev/null
for edit in 'del(.reports.M413)' '.reports.extra=[]' '.inputs.M10="altered"' \
    '.reports.M0=["changed parent"]' '.reports.M410=["changed extension"]' \
    '.reports.M501=["error: refused"]' '.reports.M500=["sorryAx"]' '.reports.M500=[1]'; do
    jq -S "$edit" observed > bad
    reject cold_record cold reference bad parent
done
jq 'del(.sources.M511)' generated > bad
reject cold cold bad "$@"
jq '.inputs.extension.M0=.inputs.prior.M0 | .replay.M0=[]' inner > altered
reject cold cold generated frame altered machine ordered traced vacancy weights
jq --arg tag "$(shasum -a 256 altered | cut -d' ' -f1)" '.incremental.inner=$tag' cold > changed
reject cold changed generated frame altered machine ordered traced vacancy weights
echo 'Matched the traced audit, seven synthetic incremental ledgers and 516 source entries.'
