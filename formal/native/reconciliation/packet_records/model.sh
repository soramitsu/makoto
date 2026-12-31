#!/bin/sh
# model.sh DIR PACKETS EFFECT_INDEX [py]: write a checkout with stub tools,
# the nested packets of all stages and an assurance packet. PACKETS and
# EFFECT_INDEX are readers. They compute the recorded inventories. With py,
# the parent of the assurance packet names a Python verifier. The contents
# are made up. Only the shapes and sizes are those that the drivers require.
# All stubs are shell text. Set PYTHON to repo/calls/python to run the ones
# that stand for a Python tool.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
from=$(dirname "$here")
packets=$2
index=$3
kind=${4:-sh}
sh "$here/fixture.sh" "$1"
cd "$1"
top=$(pwd -P)
sums() {
    if command -v sha256sum >/dev/null 2>&1; then sha256sum "$@"; else shasum -a 256 "$@"; fi
}
sha() { sums "$1" | cut -d' ' -f1; }
native=repo/formal/native/reconciliation
lean=repo/formal/lean/audit
mkdir -p $native/packets $native/packet_records $lean/NativeProof repo/docs repo/formal/ledger repo/calls
cp "$from/packet_host.sh" "$from/json_host.sh" "$from/semantics_packet.sh" "$from/assurance_packet.sh" $native/
cp "$from"/packets/*.json $native/packets/
cp commands.json $native/packet_records/
for reader in packets packet_records sail_archive effect_index; do
    mkdir -p $native/$reader/src
    echo "$reader" >$native/$reader/Kamotsu.toml
done
echo 'the task list' >repo/docs/native-proof-tasks.md

# Each stub records its name and arguments as one line, then prints two.
stub() { # FILE [INTERPRETER]
    printf '#!%s\n' "${2:-/bin/sh}" >"$1"
    cat >>"$1" <<'END'
set -eu
at=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
top=$at
while [ ! -d "$top/calls" ]; do top=$(dirname "$top"); done
line=${0##*/}
for arg do line="$line	$arg"; done
printf '%s\n' "$line" >>"$top/calls/log"
printf 'first line\n  checked %s  \n\n' "${0##*/}"
END
}
cat >repo/calls/python <<'END'
#!/bin/sh
[ "$1" = -OBS ] || exit 2
shift
exec /bin/sh "$@"
END
chmod +x repo/calls/python
jq -r '.[][][0]' $(for s in retry operands inner effects integrated concrete closure semantics; do echo "$from/packets/$s.json"; done) |
    sort -u >tools
while read -r tool; do
    name=${tool#*/}
    case $tool in
        arm/*) if [ -f "$from/$name.sh" ]; then stub "$native/$name.sh"; else stub "$native/$name.py"; fi ;;
        s1/combined|s1/unified) stub "$lean/S1/$name.sh" '/usr/bin/env bash' ;;
        s1/*) stub "$lean/S1/$name.sh" ;;
    esac
done <tools
rm tools
for name in loop_cut loop_initialization; do stub $lean/NativeProof/$name.sh '/usr/bin/env bash'; done
for name in semantics_bodies semantics_flags semantics_threaded runtime_repair runtime_replay_packet; do stub $native/$name.py; done
for name in data_call data_full data_static data_goal data_cert; do stub $lean/S1/$name.sh; done
stub repo/formal/ledger/ledger.sh
chmod +x repo/formal/ledger/ledger.sh

# The recorded observations and the inventories derived from them.
mkdir -p data
(
    cd data
    sed -n "/^awk '\$/,/^}'\$/p" "$from/packets/test.sh" >population.sh
    sh population.sh
    "$packets" inventory integrated "$from/packets/manifest.json" effects >integrated.csv
    "$packets" inventory concrete "$from/packets/manifest.json" integrated.csv scalar vector cases replay supplement >concrete.csv
    "$packets" inventory closure "$from/packets/manifest.json" concrete.csv report bank memory verdicts first last >closure.csv
    jq -cn -f "$from/effect_index/fixture.jq" | jq -c '.[]' | awk '{ print >("arg" NR) }'
)

# seal NAME COUNT: the source list, the digests and the archive of a stage.
x=$(sha repo/src/x)
task=docs/native-proof-tasks.md
listing() { # COUNT [LATER]
    jq -n --argjson n "$1" --arg x "$x" --arg task $task --arg doc "$(sha repo/$task)" --arg later "${2:-}" \
        --arg exec "$(sha repo/crates/makoto-interp/src/exec.rs)" '{base_commit:"revision", source_files:
        ([range($n - 1) | {"src/x\(.)":$x}] | add + {($task):$doc} +
        (if $later == "" then {} else {"crates/makoto-interp/src/exec.rs":$exec} end))}'
}
awk 'BEGIN { for (i = 1449; i < 1460; i++) { file = "repo/src/x" i; print "x" >file; close(file) } }'
seal() {
    (
        cd "$1"
        find . -type f ! -name SHA256SUMS | sed 's,^\./,,' | LC_ALL=C sort >"$top/names"
        # The modeled names have no spaces.
        # shellcheck disable=SC2046
        sums $(cat "$top/names") >SHA256SUMS
    )
}
manifest() { # PARENT STAGE: record the digest of a parent archive
    jq --arg s "$2" --arg d "$(sha "packets/$1.zip")" '.[$s].sha = $d' $native/packets/manifest.json >next
    mv next $native/packets/manifest.json
}
mkdir -p packets/stages
pack() { # NAME FOLDER: archive one stage for the next one
    seal "packets/$2"
    (cd packets; rm -f "$1.zip"; zip -qr "$1.zip" "$2")
    printf '%s\n' "$2" >"packets/stages/$1"
}
counts='dispatch:1380 retry:1385 operands:1388 inner:1390 effects:1395 integrated:1400 concrete:1408 closure:1456'
b=packets/qualification-sail-20261221
mkdir -p $b/s1 $b/inputs/new/arm-v9.4-a/src
echo sail >$b/s1/input
pack base qualification-sail-20261221
parent=base
for row in $counts; do
    stage=${row%:*}
    folder=qualification-$stage-20261222
    if [ "$stage" = dispatch ]; then folder=qualification-dispatch-20261221; fi
    p=packets/$folder
    mkdir -p "$p"
    cp "packets/$parent.zip" "$p/"
    manifest $parent "$stage"
    listing "${row#*:}" >"$p/sources.json"
    cp repo/$task "$p/$parent-task-list.md"
    case $stage in
        dispatch) mkdir -p $p/arm64/compiler/execution-formals $p/s1 ;;
        inner) mkdir -p $p/join $p/effects $p/s1 ;;
        effects)
            cp data/effects $p/targets.csv
            mkdir -p $p/graph $p/values $p/a32 $p/mops $p/predicate $p/remaining $p/search $p/vector ;;
        integrated) cp data/integrated.csv $p/targets.csv ;;
        concrete)
            cp data/concrete.csv $p/targets.csv
            mkdir -p $p/scalar $p/vector $p/replay $p/supplement
            cp data/scalar $p/scalar/targets.json
            cp data/vector $p/vector/targets.json
            cp data/cases $p/replay/inventory.json
            cp data/replay $p/replay/independent.txt
            cp data/supplement $p/supplement/independent.txt
            cp data/first $p/replay/c-memory.txt
            cp data/last $p/supplement/c-memory.txt
            echo memo >$p/z3_problems ;;
        closure)
            cp data/closure.csv $p/targets.csv
            mkdir -p $p/execution $p/core-goals
            for name in bank memory verdicts; do cp data/$name $p/execution/$name.txt; done
            jq --arg a "$(sha data/bank)" --arg b "$(sha data/memory)" --arg c "$(sha data/verdicts)" \
                '. + {files:{"bank.txt":$a, "memory.txt":$b, "verdicts.txt":$c}}' data/report >$p/execution/report.json
            echo goals >$p/core-goals/goals.txt ;;
    esac
    # Place the inputs of the effect inventory that belong to this stage.
    jq -r --arg s "$stage" '.effects | to_entries[] | select(.value[0] == $s) | "\(.key) \(.value[1]) \(.value[3]) \(.value[4])"' \
        "$from/packets/inputs.json" >places
    while read -r n path first second; do
        cp "data/arg$((2 * n + 1))" "$p/$path/$first.json"
        cp "data/arg$((2 * n + 2))" "$p/$path/$second.json"
        jq -n --arg a "$(sha "$p/$path/$first.json")" --arg b "$(sha "$p/$path/$second.json")" --arg f "$first.json" --arg s "$second.json" \
            '{files:{($f):$a, ($s):$b}}' >"$p/$path/report.json"
        jq --argjson n "$n" --arg d "$(sha "$p/$path/report.json")" '.effects[$n][2] = $d' $native/packets/inputs.json >next
        mv next $native/packets/inputs.json
    done <places
    pack "$stage" "$folder"
    parent=$stage
done
jq --arg p "$(sha data/integrated.csv)" --arg m "$(sha packets/qualification-concrete-20261222/z3_problems)" \
    --arg e "$(sha packets/qualification-closure-20261222/execution/report.json)" \
    '.prior = $p | .memo = $m | .execution = $e' $native/packets/inputs.json >next
mv next $native/packets/inputs.json
rm places

# The later stages read a table with the full population. The inventory of
# the effects stage has its own small population, so give it another folder.
mkdir packets/own
cp -R packets/qualification-effects-20261222 packets/own/
(
    cd data
    set --
    for n in 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22; do set -- "$@" "arg$n"; done
    "$index" "$@" >inventory
    sed '1,/^$/d' inventory >"$top/packets/own/qualification-effects-20261222/targets.csv"
)
seal packets/own/qualification-effects-20261222

# The semantics packet is the modeled release with the earlier stages below it.
p=packets/qualification-semantics-20261222
mv release $p
manifest closure semantics
cp packets/closure.zip $p/
cp repo/$task $p/closure-task-list.md
listing 1457 later >$p/sources.json
verifier=formal/native/reconciliation/semantics_packet.$kind
if [ $kind = py ]; then
    # It describes the restored tree and the environment that it received.
    cat >$native/semantics_packet.py <<'END'
# The Python drivers need tools in S1 that the shell drivers do not. The
# extension of a check depends on whether its shell driver exists yet.
find . -type f | sed 's,^\./,,' | grep -v '^formal/lean/audit/S1/[a-z_0-9]*\.py$' |
    sed -E 's/\.(py|sh)$//' | LC_ALL=C sort -u >"$TMPDIR/files"
if command -v sha256sum >/dev/null 2>&1; then sum=$(sha256sum <"$TMPDIR/files"); else sum=$(shasum -a 256 <"$TMPDIR/files"); fi
echo "$(wc -l <"$TMPDIR/files" | tr -d ' ') files ${sum%% *}"
rm "$TMPDIR/files"
echo "text $(cat src/x5) arguments ${1##*/} $2 $3"
echo "variables$(env | sed -nE 's/^(PATH|TMPDIR|HOME|PACKETS|MAKOTO_DRIVER)=.*/ \1/p' | LC_ALL=C sort | tr -d '\n')"
END
fi
jq --arg name $verifier --arg d "$(sha repo/$verifier)" '.source_files[$name] = $d' $p/sources.json >next
mv next $p/sources.json
pack semantics qualification-semantics-20261222

# The assurance packet. One source differs from the text in its parent. The
# checkout matches the earlier packets until x5 is copied to repo/src.
p=packets/qualification-assurance-20261224
rm -r root/superseded before restored
mv root $p
mkdir -p $p/superseded/src $p/bodies $p/policy
echo changed >x5
jq --arg d "$(sha x5)" '.source_files["src/x5"] = $d' packets/qualification-semantics-20261222/sources.json >$p/sources.json
cp repo/src/x $p/superseded/src/x5
cp packets/semantics.zip $p/
cp repo/$task $p/semantics-task-list.md
echo 'the runtime' >$p/policy/sail.c
echo 'the model' | gzip -c >$p/bodies/armv9.c.gz
echo 'the program' | gzip -c >$p/policy/armv9.gz
echo 'the object' | gzip -c >$p/policy/armv9.o.gz
seal $p
jq --arg s "$(sha packets/semantics.zip)" '.semantics = $s | .previous = 1459' pins.json >$native/packet_records/pins.json
jq --argjson core "$(jq -c .core "$from/assurance_pins.json")" '.core = $core' assurance.json >$native/assurance_pins.json
# The copied tree leaves these folders out.
for name in target node_modules libraries/norito libraries/sha2 site; do mkdir -p repo/$name; echo "$name" >repo/$name/left-out; done
mkdir -p repo/libraries/kept/target
echo kept >repo/libraries/kept/file
rm -r data names
