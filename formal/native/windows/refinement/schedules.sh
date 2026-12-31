#!/bin/sh
# Invoked in test.sh's temporary directory with the three native readers.
set -eu
writer=$1 entry=$2 pair=$3
refuse() {
    rc=0
    "$@" >partial 2>error || rc=$?
    if [ "$rc" != 1 ] || [ -s partial ] || [ ! -s error ]; then
        echo "expected refusal for $*" >&2
        cat error >&2
        exit 1
    fi
}
printf '%s\n' '{"mode":"parse","lines":["2 3","1 1 1\tfirst","\tlast"]}' >graph
test "$("$writer" graph)" = '[["first","last"],[[1,1,1],[]]]'
for edit in '.lines=[]' 'del(.lines[-1])' '.lines[0]="2 4"' '.lines=["1 1","1\tfirst"]' \
            '.lines=["1 1","-1\tfirst"]' '.lines=["1 1","0\t"]' '.lines=["1 1","0 first"]'; do
    jq "$edit" graph >bad
    refuse "$writer" bad
done
while read -r name lengths; do
    size=$(printf %s "$lengths" | jq add)
    hex=$(awk -v n="$size" 'BEGIN {for (i=0; i<n; i++) printf "%02x", i}')
    jq -n --arg name "$name" --argjson lengths "$lengths" --arg data "$hex" \
        '{mode:"split",name:$name,lengths:$lengths,data:$data}' >split
    "$writer" split >chunks
    jq -e --argjson lengths "$lengths" --argjson n "$size" \
        'map(length)==$lengths and add==[range($n)]' chunks >/dev/null
    for edit in '.data=.data[:-2]' '.data+="21"'; do
        jq "$edit" split >bad
        refuse "$writer" bad
    done
done <<'EOF'
mask [6,6]
codec [6,3,3]
ledger [5,3,3,3,6]
fill [2,2,2,2,1,2,2,2,2,1,2,2,2,2,1]
search [1,1,4,1,1,1,1,1,4,1,9,2]
divrem [2,1,2,1,2,1,1,1,9,1,9,1,9,1]
transfer [5,3,3,6,3,3,6,3,21]
EOF

printf ranges >ranges
for n in 1 2 3 6 11; do
    printf %s "$n" >jobs
    "$pair" ranges jobs >bounds
    jq -e 'reduce .[] as $row (0; if $row[0]==. and $row[1]>. then $row[1] else error end)
        | .==65793' bounds >/dev/null
done
printf compare >compare
dd if=/dev/zero of=statuses bs=65793 count=1 2>/dev/null
test "$("$pair" compare statuses statuses)" = "$(shasum -a 256 statuses | cut -d' ' -f1)"
for size in 65792 65794; do
    dd if=/dev/zero of=wrong bs="$size" count=1 2>/dev/null
    refuse "$pair" compare wrong statuses
    grep -Fq incomplete error
done
for case in 0:0000 258:0102 65535:ffff 65536:00 65791:ff 65792:EOF; do
    cp statuses changed
    printf '\001' | dd of=changed bs=1 seek="${case%:*}" conv=notrunc 2>/dev/null
    refuse "$pair" compare statuses changed
    grep -Fq "input ${case#*:}: Core 0, PE 1" error
done

# This independent table also fixes the exact sequence of release samples.
cat >samples <<'EOF'
[["",16,"input := [.eof, .eof]"],
 ["00",249,"input := [.byte 0, .eof]"],
 ["ff",248,"input := [.byte 255, .eof]"],
 ["0000",0,"input := [.byte 0, .byte 0]"],
 ["ff00",255,"input := [.byte 255, .byte 0]"],
 ["00ff",1,"input := [.byte 0, .byte 255]"],
 ["ffff",0,"input := [.byte 255, .byte 255]"],
 ["1122",239,"input := [.byte 17, .byte 34]"],
 ["807f",1,"input := [.byte 128, .byte 127]"],
 ["112233",239,"input := [.byte 17, .byte 34, .byte 51]"]]
EOF
hex() { od -An -v -tx1 | tr -d ' \n'; }
printf 'read_byte: stdin read failed\n' >read
printf 'scratch_bytes allocation failed\n' >alloc
jq --arg read "$(hex <read)" --arg alloc "$(hex <alloc)" \
   '{mode:"samples",name:"pair",pairs:map(.[0]),output:"",status:16,read:$read,alloc:$alloc}' samples >request
"$entry" request >actual
jq -e --slurpfile rows samples '.==$rows[0]' actual >/dev/null
jq '.mode="cases"' request >cases
"$entry" cases >actual
jq --rawfile read read --rawfile alloc alloc '
    def diagnostic: explode|map(tostring)|join(", ");
    map([(if .[0]=="" then "entry" else "pair_"+.[0] end), .[2], "⟨[], \(.[1]), [], []⟩"]) +
    [["second_read_error","input := [.byte 12, .error 5]","⟨[], 1, [\($read|diagnostic)], []⟩"],
     ["second_pipe_eof","input := [.byte 0, .error 109]","⟨[], 249, [], []⟩"],
     ["second_allocation_error","input := [.eof, .eof], failAllocationAt := some 1",
      "⟨[], 1, [\($alloc|diagnostic)], [4]⟩"]]' samples >observations
jq -e --slurpfile rows observations '.==$rows[0]' actual >/dev/null
jq 'def proof: "\u0027"+.+"\u0027 depends on axioms: [propext, Classical.choice, Quot.sound]";
    {mode:"log",names:map(.[0]),log:([.[]|"Except.ok 1",(.[0]|proof)]+[("pair_suffix"|proof)])}' actual >schedule
"$entry" schedule >checked
jq -e 'length==13 and all(.[];.==1)' checked >/dev/null
jq 'del(.log[-1])' schedule >bad
refuse "$entry" bad
for name in transfer search divrem mask codec fill ledger workspace octet pair; do
    case "$name" in
        pair) jq 'map([.[0],"",.[1]])' samples >runs ;;
        octet) awk 'BEGIN {printf "[[\"\",\"\",77]"; for(i=0;i<256;i++)
            printf ",[\"%02x\",\"\",%d]",i,(i+1)%256;print "]"}' >runs ;;
        workspace) echo '[["","",36]]' >runs ;;
        *) echo '[["","",0]]' >runs ;;
    esac
    jq --arg name "$name" --slurpfile rows runs \
        '.mode="reference"|.name=$name|.runs=$rows[0]' request >reference
    "$entry" reference >checked
    jq -e --slurpfile rows runs '.==($rows[0]|map(.[0]))' checked >/dev/null
    jq '.mode="inputs"|.runs=[]' reference >query
    "$entry" query >inputs-list
    cmp inputs-list checked
done

cat >workspace <<'EOF'
{"mode":"log","names":["entry","allocation_error"],"log":[
 "Except.ok 299","'entry' depends on axioms: [propext, Classical.choice, Quot.sound]",
 "Except.ok 196","'allocation_error' depends on axioms: [propext, Classical.choice, Quot.sound]"]}
EOF
test "$("$entry" workspace)" = '{"entry":299,"allocation_error":196}'
for edit in '.log|=reverse' '.log+=["extra"]' '.log=.log[:2]' '.log[0]="Except.error stopped"' \
            '.log[1]|=sub("Quot.sound";"Quot.sound, sorryAx")' \
            '.log[1]|=sub("Quot.sound";"Lean.ofReduceBool")'; do
    jq "$edit" workspace >bad
    refuse "$entry" bad
done
echo 'Checked seven writer schedules, all ten sample sets and the 65,793 pair statuses.'
