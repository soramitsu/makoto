#!/usr/bin/env bash
# Run the independent evaluator with the proof search of one private source
# copy. The goal checker decides edits, inputs and reports.
set -eo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$here/../.." && pwd -P)
usage() {
    cat <<'HELP'
Usage: bash goals.sh --work DIR [--seeds FIRST END] [--jobs N] [--built]
       [--changes N] [--tries N] [--most N] [--hides] [--attack N]
       [--controls [NAME ...]] [--more N] [--core FILE ...] [--report FILE]
Use a dedicated work directory. Programs, observer output and harness are
replaced there. Core inputs must have names ending in .v1.json or .v2.json.
HELP
}
bad() { usage >&2; exit 2; }
work='' report='' first=0 end=40 jobs=4 built=0
changes=20 tries=40 most=100 more=60 hides=0 attempts=0 checks=0
core=() selected=()
while (($#)); do
    flag=$1
    shift
    case $flag in
        --work|--report|--jobs|--changes|--tries|--most|--more|--attack)
            (($#)) && [[ -n $1 && $1 != --* ]] || bad
            case $flag in
                --work) work=$1 ;; --report) report=$1 ;; --jobs) jobs=$1 ;;
                --changes) changes=$1 ;; --tries) tries=$1 ;; --most) most=$1 ;;
                --more) more=$1 ;; --attack) attempts=$1 ;;
            esac
            shift ;;
        --seeds) (($# >= 2)) || bad; first=$1; end=$2; shift 2 ;;
        --core|--controls)
            if [[ $flag == --core ]]; then core=(); else selected=(); checks=1; fi
            while (($#)) && [[ $1 != --* ]]; do
                if [[ $flag == --core ]]; then
                    [[ $1 == *.v[12].json && $1 != *$'\n'* && $1 != *$'\r'* && -f $1 ]] || bad
                    core+=("$(cd "$(dirname "$1")" && pwd -P)/$(basename "$1")")
                else
                    selected+=("$1")
                fi
                shift
            done ;;
        --built) built=1 ;;
        --hides) hides=1 ;;
        --help|-h) usage; exit 0 ;;
        *) bad ;;
    esac
done
[[ -n $work && $jobs =~ ^[1-9][0-9]*$ && $most =~ ^[1-9][0-9]*$ ]] || bad
for n in "$changes" "$more" "$tries" "$attempts"; do [[ $n =~ ^[0-9]+$ ]] || bad; done
mkdir -p -- "$work"
work=$(cd "$work" && pwd -P)
stage=$(mktemp -d "$work/.goal-search.XXXXXXXX")
trap 'rm -rf "$stage"' EXIT
trap 'exit 1' HUP INT TERM
checker=$(sh "$here/goal_checks/build.sh" "$stage")
checker=$(realpath "$checker")
"$checker" plan >"$stage/plan"
"$checker" seeds "$first" "$end" >"$stage/seeds"
places=$(wc -l <"$stage/plan" | tr -d ' ')
cut -d ' ' -f 2 "$stage/plan" >"$stage/names"
for key in "${selected[@]}"; do grep -Fxq -- "$key" "$stage/names" || bad; done

# Generate all input programs before activating any controlled changes.
generator=$(sh "$here/programs/build.sh" "$stage")
folder=$work/programs
mkdir "$stage/programs"
while read -r seed label; do
    "$generator" data "$seed" "$here/programs/templates/data.mkt.in" >"$stage/programs/data-$label.mkt"
    for family in arithmetic contracts; do
        "$generator" "$family" "$seed" 4 15 >"$stage/programs/$family-$label.mkt"
    done
    "$generator" collections "$seed" 3 - >"$stage/programs/collections-$label.mkt"
done <"$stage/seeds"
(
    cd "$root"
    {
        find formal/search/samples/{native-proof,ukehi,kamotsu-tests} -type f -name '*.txt'
        printf '%s\n' formal/search/targets/*.mkt formal/search/boundary_goals.mkt \
            formal/search/goal_checks/{rare_goals,scope_goals}.mkt
    } >"$stage/paths"
    "$checker" samples "$stage/paths" "$stage/programs"
)
: >"$stage/core"
for file in "${core[@]}"; do
    dest=$stage/programs/${file##*/}
    [[ ! -e $dest ]] || bad
    cp "$file" "$dest"
    printf '%s\n' "$file" >>"$stage/core"
done
if [[ -e $folder || -L $folder ]]; then mv "$folder" "$stage/previous"; fi
mv "$stage/programs" "$folder"
(cd "$folder"; printf '%s\n' *) >"$stage/files"

# The audited program of the arithmetic checker.
kernel=$root/formal/lean/audit/NativeProof/scalar_sources/fixture/core.json
harness=$work/harness
if (( !built )); then
    compiler=${MAKOTO_SEED:-$root/target/toolchain/makoto-seed}
    [[ $compiler == /* ]] || compiler=$PWD/$compiler
    src=$stage/source
    mkdir -p "$src/formal/search"
    cp -R "$root/toolchain" "$root/std" "$src/"
    cp -R "$here/observers" "$src/formal/search/"
    while read -r id key file; do
        if ! "$checker" patch "$id" "$src/$file" >"$stage/edit"; then
            echo "Expected one occurrence of the original text for $key in $file" >&2
            exit 1
        fi
        mv "$stage/edit" "$src/$file"
    done <"$stage/plan"
    GOAL_CC=${CC:-cc} CC=$here/goal_checks/compile.sh \
        sh "$src/formal/search/observers/build.sh" "$compiler" "$stage/harness" goal_claims
    mv -f "$stage/harness" "$harness"
fi
[[ -f $harness && -x $harness ]] || bad
(
    cd "$here"
    printf '%s\n' goals.sh boundary_goals.mkt targets/*.mkt \
        observers/{build.sh,modules.sh,so_random.mkt,so_program.mkt,sg_*.mkt,goal_claims.mkt,goal_places.mkt} \
        goal_checks/{build.sh,compile.sh,Kamotsu.toml,rare_goals.mkt,scope_goals.mkt,src/*.mkt} \
        programs/{build.sh,Kamotsu.toml,src/*.mkt,templates/data.mkt.in} >"$stage/sources"
    "$checker" identity "$first" "$end" "$changes" "$tries" "$most" "$hides" "$attempts" \
        "$stage/sources" "$stage/core" "$harness" "$stage/files" >"$stage/identity"
)

# Wait for every share. Concatenation order is the worker number, even
# when jobs finish out of order. Only the observer writes stop markers.
execute() {
    local id=$1 key=$2 count=$3 k part pid status
    local -a pids=()
    local stop=$work/stop-$key
    rm -f "$stop"
    for ((k=0; k<jobs; ++k)); do
        part=$work/part-$key-$k.jsonl
        rm -f "$part"
        (
            options=(--changes "$count" --tries "$tries" --most "$most" --attack "$attempts")
            options+=(--places "$places" --share "$k" "$jobs" --kernel "$kernel")
            if ((hides)); then options+=(--hides); fi
            if ((id)); then options+=(--only "$work/only-$key.json" --stop "$stop"); fi
            # Deep goals need more than the usual stack.
            ulimit -s "$(ulimit -H -s)" 2>/dev/null || true
            export GOAL_DEFECT=$id
            exec "$harness" "${options[@]}" "$folder"/*
        ) </dev/null >"$part" 2>"$stage/error-$k" &
        pids+=("$!")
    done
    : >"$stage/codes"
    for pid in "${pids[@]}"; do
        status=0
        wait "$pid" || status=$?
        printf '%s\n' "$status" >>"$stage/codes"
    done
    for ((k=0; k<jobs; ++k)); do
        part=$work/part-$key-$k.jsonl
        cat "$stage/error-$k" >&2
        cat "$part"
    done >"$stage/$key.rows"
}

execute 0 plain "$changes"
"$checker" plain "$stage/identity" "$stage/plain.rows" "$stage/files" "$stage/codes" "$jobs" "$stage/plain"
: >"$stage/controls"
trials=0
if ((checks)); then
    while read -r id key _; do
        if ((${#selected[@]})); then
            take=0
            for request in "${selected[@]}"; do
                if [[ $request == "$key" ]]; then take=1; fi
            done
            if (( !take )); then continue; fi
        fi
        "$checker" select "$stage/plain.rows" "$id" >"$stage/only"
        mv "$stage/only" "$work/only-$key.json"
        execute "$id" "$key" "$more"
        "$checker" control "$id" "$work/only-$key.json" "$stage/$key.rows" "$stage/codes" "$jobs" "$stage/$key"
        cat "$stage/$key" >>"$stage/controls"
        trials=$((trials + 1))
    done <"$stage/plan"
fi
status=0
"$checker" report "$stage/plain" "$stage/controls" "$trials" "$more" "$stage/report" || status=$?
if ((status > 1)) || [[ ! -s $stage/report ]]; then exit 2; fi
if [[ -n $report ]]; then cp "$stage/report" "$report"; fi
exit "$status"
