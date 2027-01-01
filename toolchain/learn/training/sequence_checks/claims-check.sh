#!/bin/sh
# Recompute claims from published packages without their training inputs.
set -eu
[ "$#" -ge 2 ] || { echo 'usage: claims-check.sh SEED KAMOTSU [CASE ...]' >&2; exit 2; }
absolute() { case "$1" in /*) printf '%s\n' "$1" ;; *) printf '%s\n' "$PWD/$1" ;; esac; }
seed=$(absolute "$1")
driver=$(absolute "$2")
shift 2
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../../.." && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-claims.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$tmp/home" "$tmp/work"
export LC_ALL=C HOME="$tmp/home" TMPDIR="$tmp/work" XDG_CACHE_HOME="$tmp/cache" ELAN_HOME="$tmp/no-elan"
export OPTIMIZE=${OPTIMIZE:--O0} KAMOTSU_EVIDENCE_CACHE=off
sh "$here/reader-build.sh" "$seed" "$tmp/check"
cd "$tmp"
fail() {
    echo "claim check failed for $name $scope ($1)" >&2
    tail -n 3 events log | cut -c1-400 >&2
    exit 1
}
learn() {
    (cd "$input" && "$driver" --package "$PWD" --message-format json learn "$@" \
        --item "$item" --as "$target" --out "$out" --prove-equivalent "$scope") >events 2>log
}
replay() {
    "$driver" --package "$out" --message-format json learn --check-equivalence 2>log
}
refuse_replay() {
    code=0
    replay >events || code=$?
    [ "$code" = 1 ] && ./check refused events K0603 "$1" || fail "$1"
}
reject() {
    reason=$1
    shift
    out=$tmp/$name-refused
    code=0
    learn "$@" || code=$?
    [ "$code" = 1 ] && [ ! -e "$out" ] && [ ! -L "$out" ] || fail "$reason"
    ./check refused events K0603 "$reason" || fail "$reason"
    echo "$name $scope refused as expected"
}
prove() {
    out=$tmp/$name-$scope
    learn "$@" || fail learn
    cmp "$input/Kamotsu.toml" "$out/Kamotsu.toml"
    if [ "$1" = --compare ]; then
        module=src/${item%%::*}.mkt
        cmp "$input/$module" "$out/$module"
    fi
    mv "$input" offline
    replay >replay || fail replay
    ./check "$mode" events "$out/learn.json" replay "$shape" "$scope" "$item" "$target" >changed || fail report
    case "$mode-$shape-$scope" in
        length-graph-domain.json)
            [ -s changed ] || fail mutation
            mv "$out/learn.json" original
            mv changed "$out/learn.json"
            refuse_replay 'proof differs from recomputation'
            mv original "$out/learn.json"
            file=$out/src/flow.mkt
            sed 's/x\[j\] >= 5/x[j] >= 6/' "$file" >edited
            ! cmp -s edited "$file" || fail edit
            mv edited "$file"
            refuse_replay 'equivalence source mismatch' ;;
        function-*|generalize-*|length-*) [ ! -s changed ] || fail unexpected ;;
        *)
            [ -s changed ] || fail mutation
            mv changed "$out/learn.json"
            refuse_replay 'proof differs from recomputation' ;;
    esac
    mv offline "$input"
    echo "$name $scope passed"
}
[ "$#" != 0 ] || set -- nested-fusion dependent-fusion allocations fusion \
    function-graph function-tree generalize-graph generalize-tree length-graph length-tree
for name do
    case "$name" in
        nested-fusion|dependent-fusion|allocations|fusion|function-graph|function-tree|generalize-graph|generalize-tree|length-graph|length-tree) ;;
        *) echo "unknown case $name" >&2; exit 2 ;;
    esac
    source=$root/examples/learn-$name
    input=$tmp/$name
    mkdir "$input"
    cp -R "$source/Kamotsu.toml" "$source/src" "$input/"
    for file in inputs.json domain.json failures.json; do
        if [ -f "$source/$file" ]; then cp "$source/$file" "$input/"; fi
    done
    shape=graph
    mode=$name
    scope=all
    case "$name" in
        nested-fusion|dependent-fusion)
            item=pairs::split
            target=pairs::joined
            if [ "$name" = nested-fusion ]; then
                file=$input/src/pairs.mkt
                awk '!done && /vec_push\(&mut out, a\);/ {
                    print "        let extra = vec_try_reserve(&mut out,1); if !extra {return vec_new();}"
                    done=1
                } {print} END {if (!done) exit 1}' "$file" >edited
                mv edited "$file"
            fi
            prove --compare ;;
        allocations)
            item=retry::bulk
            target=retry::small
            scope=domain.json
            prove --compare
            file=$input/src/retry.mkt
            sed '/pub fn small/,$s/return Err(AllocError);/return Ok(vec_new());/g' "$file" >edited
            ! cmp -s edited "$file" || fail edit
            mv edited "$file"
            scope=ordinary.json
            printf '%s\n' '{"kind":"graph","max_nodes":2,"max_edges":1,"values":[0,3,7,255]}' >"$input/$scope"
            out=$tmp/ordinary
            learn --compare || fail ordinary
            replay >replay || fail ordinary
            scope=domain.json
            reject 'failures [0, 1]' --compare ;;
        fusion)
            item=flow::incoming
            target=flow::amounts
            set -- --architecture gnn --hidden-width 2 --hops 1 --inputs inputs.json \
                --max-error 0 --selection native --output-length predicate
            prove "$@"
            file=$input/src/flow.mkt
            awk '{print} /let mut out: Vec<\[u8; 2\]> = vec_new\(\);/ {
                print "        let initialized = vec_try_reserve(&mut out,8);"
                print "        if !initialized {return vec_new();}"
                done++
            } END {if (done!=1) exit 1}' "$file" >edited
            mv edited "$file"
            reject 'executable Core differs' "$@"
            scope=all-success
            prove "$@" ;;
        *)
            mode=${name%-*}
            shape=${name#*-}
            if [ "$shape" = graph ]; then
                item=flow::incoming
                target=flow::amounts
                set -- --architecture gnn --hidden-width 1 --hops 1
            else
                item=tree::labels
                target=tree::both
                set -- --architecture fold --hidden-width 2
            fi
            if [ "$mode" = length ]; then
                set -- "$@" --inputs inputs.json --max-error 0 --output-length learned
                prove "$@" --selection static
                scope=domain.json
                prove "$@" --selection native
                if [ "$shape" = graph ]; then
                    file=$input/src/flow.mkt
                    sed 's/x\[j\] >= 5/x[j] >= 5 \&\& x[j] != 77/' "$file" >edited
                    ! cmp -s edited "$file" || fail edit
                    mv edited "$file"
                    scope=larger.json
                    printf '%s\n' '{"kind":"graph","max_nodes":1,"max_edges":0,"values":[4,5,77]}' >"$input/$scope"
                    reject 'equivalence counterexample' "$@" --selection static
                    ./check refused events K0603 '77' || fail witness
                    scope=all
                    reject 'executable Core differs' "$@" --selection static
                fi
                continue
            fi
            set -- "$@" --inputs inputs.json --max-error 0 --output-length "$mode"
            for scope in all domain.json; do prove "$@" --selection native; done
            if [ "$mode" = function ]; then
                scope=failures.json
                prove "$@" --selection native
            elif [ "$shape" = graph ]; then
                file=$input/src/flow.mkt
                sed 's/let halt = if (a %/let halt = if a == 1u8 { true } else if (a %/' "$file" >edited
                ! cmp -s edited "$file" || fail edit
                mv edited "$file"
                scope=domain.json
                reject 'equivalence counterexample' "$@"
            fi ;;
    esac
done
