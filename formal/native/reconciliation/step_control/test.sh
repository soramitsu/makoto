#!/bin/sh
# Compare every reader with the values recorded by the prior readers.
# Usage: test.sh [EXECUTABLE]
set -eu
# Bash keeps set -e in command substitutions only in POSIX mode.
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
work=$(mktemp -d)
finished=
trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 0 ]; then
    mkdir "$work/package"
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/package/"
    "${KAMOTSU:-kamotsu}" --package "$work/package" build >&2
    bin=$work/package/target/debug/step_control
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
gzip -dc "$here/fixtures.json.gz" >all.json
jq .expected all.json >want.json

die() { printf '%s\n' "$1" >&2; exit 1; }
digest() { shasum -a 256 "$1" | cut -d' ' -f1; }
want() { jq -er "$1" want.json; }
# same NAME FILE compares exact bytes. value NAME FILE compares a document.
same() { [ "$(digest "$2")" = "$(want "$1")" ] || die "different $1"; }
value() { jq -jcS . "$2" >canonical; same "$1" canonical; }
# refuse REASON ARGUMENT...
refuse() {
    reason=$1
    shift
    code=0
    "$bin" "$@" >partial 2>log || code=$?
    [ "$code" = 1 ] || die "status $code instead of a refusal: $reason"
    [ ! -s partial ] || die "output with a refusal: $reason"
    [ "$(cat log)" = "$reason" ] || die "wanted $reason, got $(cat log)"
}
# every KEY checks each file named in one table of digests.
every() {
    for file in $(want "$1 | keys[]"); do same "$1[\"$file\"]" "$file"; done
}

mkdir src rt
jq -c '.files | to_entries[]' all.json >files
while IFS= read -r entry; do
    name=$(printf '%s\n' "$entry" | jq -r .key)
    case $name in
        arith.sail) name=rt/$name ;;
        *.sail) name=src/$name ;;
    esac
    printf '%s\n' "$entry" | jq -j .value >"$name"
done <files

# pins PLAN MODEL prints a plan that names the small inputs.
pins() {
    set -- "$1" "$2" '{}'
    for file in src/*.sail rt/*.sail; do
        set -- "$1" "$2" "$(printf '%s' "$3" | jq -c --arg k "${file#*/}" --arg v "$(digest "$file")" '.[$k]=$v')"
    done
    jq --argjson all "$3" --arg model "$(digest "$2")" \
        '.model=$model | .sources|=with_entries(.value=$all[.key])' "$here/$1.json"
}

# The original wrappers, their graph and the repaired copy.
pins plan control.c >plan.json
mkdir out work corrected
"$bin" compare plan.json src control.c out work
every .compare
value .sail work/sail-graph.json
"$bin" index control.c >reply
value .index reply
"$bin" spans control.c >reply
value .spans reply
"$bin" abi control.c >reply
same .abi reply
repair=$here/../wrapper_repair/plan.json
swap() {
    jq -Rsj --slurpfile plan "$repair" 'reduce $plan[0].edits[] as $e (.; split($e[0])|join($e[1]))' "$1"
}
swap work/repair.c >both.c
swap control.c >derived.c
mkdir fixed
"$bin" corrected plan.json control.c both.c fixed derived.c corrected
every .corrected
[ "$(jq -cS . fixed/corrected.json)" = "$(want .repair | jq -cS .)" ] || die 'different corrected summary'
jq -Rsj 'split("z__CycleEnd(UNIT);")|join("z__CycleEnd((UNIT));")' derived.c >unrelated.c
if cmp -s derived.c unrelated.c; then die 'inactive edit'; fi
mkdir other
refuse 'unrelated edit step_model' corrected plan.json control.c both.c other unrelated.c other

# Head, statements and flat rows of every definition, and the lowering of
# a build that clears its bit vectors by a call.
"$bin" index control.c >index
jq -Rsc --slurpfile at index '. as $text | $at[0] | [keys[] as $k | $text[.[$k][0]:.[$k][1]] | ["body",.],["rows",.]]' \
    control.c >requests
"$bin" batch requests >reply
value .bodies reply
"$bin" index fixed.c >index
for name in z__FetchInstr zstep_model; do
    jq -Rsj --slurpfile at index --arg k "$name" '$at[0][$k] as $s | .[$s[0]:$s[1]]' fixed.c >body
    "$bin" definition fixed.c "$name" | cmp - body
done
"$bin" source src/fetch.sail __FetchInstr >reply
same .source reply
refuse 'expected one definition __Missing' source src/fetch.sail __Missing
i=0
while [ "$i" -lt "$(want '.unfolded|length')" ]; do
    jq -Rsc --slurpfile all want.json --slurpfile at index --argjson i "$i" \
        '$all[0].unfolded[$i] as $c | $at[0]["z"+$c[0]] as $s | .[$s[0]:$s[1]] | split($c[1]) | join($c[2])
            | [["lower","unfolded",$c[0],.]]' fixed.c >requests
    "$bin" batch requests | jq -c '.[0]' >reply
    if [ "$(jq '.[0]' reply)" = true ]; then
        value ".unfolded[$i][3]" reply
    else
        [ "$(jq -r '.[1]' reply)" = "$(want ".unfolded[$i][3]")" ] || die "different unfolded reading $i"
    fi
    i=$((i + 1))
done

# The repaired compiler, its helpers and the controls.
pins variant fixed.c >variant.json
mkdir variant vwork
"$bin" extract variant.json src rt fixed.c variant vwork
every .extract
"$bin" emission variant classes.lean >reply
same .emission reply
"$bin" controls variant.json variant classes.lean vwork
value .controls vwork/controls.json
every .bad
for size in 32 64; do
    name=zAArch${size}_ExceptionClass
    "$bin" classifier "$name" "variant/c/$name.c" >reply
    value ".classifiers.$name" reply
done
"$bin" failure vwork/zUnreachable.c >reply
value .failure reply

# The T16 branch condition and its seven edits.
pins condition control.c >condition.json
mkdir gate setup
"$bin" gate condition.json src control.c gate
"$bin" setup gate setup
value .gate.setup setup/programs.json
"$bin" definitions gate >reply
value .gate.definitions reply
"$bin" procedures gate >reply
value .gate.procedures reply
i=0
while [ "$i" -lt "$(want '.edits|length')" ]; do
    mkdir "edit$i"
    [ "$("$bin" edit condition.json "$i" gate "edit$i")" = "$(want ".edits[$i][0]")" ] || die "edit title $i"
    same ".edits[$i][2]" "edit$i/$(want ".edits[$i][1]")"
    i=$((i + 1))
done

# Changed sources and models must be refused for the recorded reason.
i=0
while [ "$i" -lt "$(want '.refusals|length')" ]; do
    jq -c ".refusals[$i]" want.json >case
    mode=$(jq -r '.[0]' case)
    file=$(jq -r '.[1]' case)
    model=control.c
    [ "$mode" != extract ] || model=fixed.c
    trial=trial$i
    mkdir "$trial" "$trial/out" "$trial/work"
    cp -R src rt "$model" "$trial/"
    case $file in
        arith.sail) path=rt/$file ;;
        *.sail) path=src/$file ;;
        *) path=$file ;;
    esac
    jq -Rsj --slurpfile c case '.[:$c[0][2]]+$c[0][4]+.[$c[0][3]:]' "$path" >"$trial/$path"
    (
        cd "$trial"
        case $mode in
            compare) pins plan "$model" ;;
            extract) pins variant "$model" ;;
            gate) pins condition "$model" ;;
        esac >plan.json
    )
    reason=$(jq -r '.[5]' case)
    case $mode in
        compare) refuse "$reason" compare "$trial/plan.json" "$trial/src" "$trial/$model" "$trial/out" "$trial/work" ;;
        extract)
            refuse "$reason" extract "$trial/plan.json" "$trial/src" "$trial/rt" "$trial/$model" "$trial/out" "$trial/work"
            ;;
        gate)
            code=0
            {
                "$bin" gate "$trial/plan.json" "$trial/src" "$trial/$model" "$trial/work" &&
                    "$bin" setup "$trial/work" "$trial/out" &&
                    "$bin" definitions "$trial/work" && "$bin" procedures "$trial/work"
            } >partial 2>log || code=$?
            if [ "$code" != 1 ] || [ "$(cat log)" != "$reason" ]; then die "wanted $reason, got $(cat log)"; fi
            ;;
    esac
    i=$((i + 1))
done
refuse 'wrong input fixed.c' compare plan.json src fixed.c out work

# Helper observations and the statements made from them.
"$bin" witnesses live.txt names >reply
same .witnesses reply
[ "$(jq -c . names)" = "$(want .names | jq -c .)" ] || die 'different witness names'
i=0
while [ "$i" -lt "$(want '.live|length')" ]; do
    jq -Rsj --slurpfile all want.json --argjson i "$i" \
        '$all[0].live[$i] as $c | split($c[0])|join($c[1])' live.txt >changed
    refuse "$(want ".live[$i][2]")" witnesses changed "names$i"
    i=$((i + 1))
done

# Transcripts, theorem queries and the closing report.
mkdir trail
printf 'lean -j1 A.lean' >trail/0.args
printf 1 >trail/0.status
printf 'caf\303\251\r\n"x"\n' >trail/0.log
jq -n '[{command:["lean","-j1","A.lean"],log:"café\n\"x\"\n",status:1}]' >sorted
"$bin" transcript trail 1 output >reply
jq '[.[0]|{command,output:.log,status}]' sorted | cmp - reply
"$bin" transcript trail 1 log >reply
jq '[.[0]|{command,status,log}]' sorted | cmp - reply
echo '["a","b"]' >pair
"$bin" queries 'One Two' Space. pair >queries
printf 'import One\nimport Two\n#print axioms Space.a\n#print axioms Space.b\n' | cmp - queries
a="'Space.a' depends on axioms: [propext, Quot.sound]"
b="'Space.b' does not depend on any axioms"
printf '%s\n%s\n' "$a" "$b" >axioms
"$bin" ledger queries axioms 'unexpected ' 'extra ' incomplete >reply
[ "$(jq -cS . reply)" = '{"Space.a":["propext","Quot.sound"],"Space.b":[]}' ] || die 'different ledger'
printf '%s\n' "$a" >axioms
refuse incomplete ledger queries axioms 'unexpected ' 'extra ' incomplete
printf '%s\n%s\n' "$b" "$a" >axioms
refuse incomplete ledger queries axioms 'unexpected ' 'extra ' incomplete
printf '%s\n%s\n%s\n' "$a" "$b" "$b" >axioms
refuse "unexpected $b" ledger queries axioms 'unexpected ' 'extra ' incomplete
printf "'Space.a' depends on axioms: [sorryAx]\n" >axioms
refuse "extra 'Space.a' depends on axioms: [sorryAx]" ledger queries axioms 'unexpected ' 'extra ' incomplete
mkdir -p packet/sub
printf x >packet/a
printf y >packet/sub/b
echo '{"z":1,"a":["é"]}' >doc
"$bin" report packet doc
jq -S --arg a "$(digest packet/a)" --arg b "$(digest packet/sub/b)" '.files={a:$a,"sub/b":$b}' doc | cmp - packet/report.json
jq -n --arg a "$(digest packet/a)" '{a:$a}' >doc
[ "$("$bin" pinned packet doc)" = ok ] || die 'no answer to pinned'
jq -n --arg a "$(digest doc)" '{a:$a}' >doc2
refuse 'wrong input a' pinned packet doc2
[ "$("$bin" agreement "$here/../top_probes/abi.json" "$repair")" = ok ] || die 'no answer to agreement'
jq '.fields|=reverse' "$here/../top_probes/abi.json" >changed
refuse 'probe ABI differs from wrapper reader' agreement changed "$repair"

printf 'Matched both wrapper models, the branch condition, %s refused edits and the proof transcript\n' \
    "$(want '.refusals|length')"
finished=yes
