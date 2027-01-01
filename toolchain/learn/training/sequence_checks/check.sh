#!/bin/sh
# Check published decoders against held-out inputs and symbolic proofs.
set -eu
if [ "$#" -lt 2 ]; then echo 'usage: check.sh SEED KAMOTSU [CASE ...]' >&2; exit 2; fi
absolute() { case "$1" in /*) printf '%s\n' "$1" ;; *) printf '%s\n' "$PWD/$1" ;; esac; }
seed=$(absolute "$1")
driver=$(absolute "$2")
shift 2
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../../.." && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-sequences.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$tmp/home" "$tmp/work"
export LC_ALL=C HOME="$tmp/home" TMPDIR="$tmp/work" XDG_CACHE_HOME="$tmp/cache" ELAN_HOME="$tmp/no-elan"
cd "$root"
sh "$here/reader-build.sh" "$seed" "$tmp/check"
if [ "$#" = 0 ]; then
    set -- stream-tree-bad stop-graph-bad sequence-graph-bad predicate-graph-bad predicate-graph-capacity
    for mode in stream stop sequence predicate; do
        for shape in graph tree; do set -- "$@" "$mode-$shape-finite" "$mode-$shape-symbolic"; done
    done
    set -- "$@" sequence-switch-finite sequence-graph-fallible stop-graph-rising stop-graph-cyclic \
        stop-graph-capped predicate-graph-bit
fi
allocation() {
    if [ ! -x "$tmp/allocate" ]; then
        sh "$here/../../proof_command/core-build.sh" "$seed" "$here/allocation_test.mkt" "$tmp/allocate"
    fi
    "$(dirname "$driver")/makotoc" emit-core "$out" >core 2>errors || fail
    "$tmp/allocate" "$1" core || fail
}
fail() {
    echo "$name failed" >&2
    for f in events replay errors; do if [ -f "$f" ]; then tail -2 "$f" | cut -c1-400 >&2; fi; done
    exit 1
}
fit() {
    status=0
    (cd input && "$driver" --package "$PWD" --message-format json learn \
        --item "$item" --as "$target" --hidden-width "$width" --max-error 0 --selection native \
        --output-length "$mode" --inputs inputs.json --prove-equivalent "$scope" --out "$out" "$@") >events 2>errors || status=$?
}
reject() {
    expected=$1
    reason=$2
    shift 2
    fit "$@"
    [ "$status" = 1 ] && [ ! -e "$out" ] && [ ! -L "$out" ] || fail
    "$tmp/check" refused events "$expected" "$reason" || fail
}
# Use the very same inputs as the emitter checks. Only the package
# command adds the finite domain, proof replay and native timing.
rows() {
    awk -v name="$1" '
        $1 == "request" { selected=($2 == name) }
        selected && $1 == "inputs" { sub(/^inputs /,""); print; count++ }
        END { exit count != 1 }
    ' "$here/../../graph_command/$2.txt" > input/inputs.json
}
run() {
    original=$root/examples/learn-$mode-$shape
    case "$name" in stop-graph-rising|stop-graph-cyclic)
        original=$here/../../graph_command/packages/$variant ;;
    esac
    mkdir "$tmp/$name"
    cd "$tmp/$name"
    mkdir input
    cp -R "$original/Kamotsu.toml" "$original/src" input/
    case "$name" in
        stop-graph-rising|stop-graph-cyclic) rows "$variant" published ;;
        stop-graph-capped) rows stop-capped refused ;;
        *) cp "$original/inputs.json" input/ ;;
    esac
    out=$PWD/model
    scope=all
    if [ "$mode" = predicate ]; then scope=all-success; fi
    case "$variant" in
        finite) scope=domain.json; cp "$original/domain.json" input/ ;;
        symbolic) ;;
        fallible)
            [ "$name" = sequence-graph-fallible ] || fail
            scope=domain.json
            cp "$original/domain.json" input/
            cp "$here"/fallible/*.mkt input/src/ ;;
        capped)
            [ "$name" = stop-graph-capped ] || fail
            reject K0603 'ends before its safety limit' "$@"
            return ;;
        rising|cyclic)
            scope=domain.json
            case "$name" in
                stop-graph-rising) domain='{"kind":"graph","max_nodes":2,"max_edges":1,"values":[0,1,9,255]}' ;;
                stop-graph-cyclic) domain='{"kind":"graph","max_nodes":2,"max_edges":0,"values":[1,2,3,255],"steps":[0,1,257]}' ;;
                *) fail ;;
            esac
            printf '%s\n' "$domain" > input/domain.json ;;
        bit)
            [ "$name" = predicate-graph-bit ] || fail
            scope=domain.json
            cp "$original/domain.json" input/
            sed 's/if a == 7u8 { true } else { a == 3u8 }/(a \& 4u8) != 0/' "$original/src/flow.mkt" > input/src/flow.mkt
            sed 's/admits \[6, 5, 4\]/admits []/g; s/(\[3\],/([4],/g' "$original/src/flow.spec.mkt" > input/src/flow.spec.mkt ;;
        bad|capacity)
            source=src/$module.mkt
            case "$name" in
                stream-tree-bad)
                    sed 's/if b == 255 { b as u8 }/if b == 255 { 254u8 }/' "$original/$source" > "input/$source"
                    domain='{"kind":"tree","max_nodes":1,"values":[255],"steps":[0,1]}' ;;
                stop-graph-bad)
                    sed 's/if k < limit {/if k < limit { if limit == 511 { return vec_new(); }/' "$original/$source" > "input/$source"
                    domain='{"kind":"graph","max_nodes":1,"max_edges":1,"values":[8],"steps":[511]}' ;;
                sequence-graph-bad)
                    sed 's/sum >= 256/sum >= 254/' "$original/$source" > "input/$source"
                    domain='{"kind":"graph","max_nodes":1,"max_edges":1,"values":[254]}' ;;
                predicate-graph-bad)
                    sed 's/if halt {/if halt || limit == 511 {/' "$original/$source" > "input/$source"
                    domain='{"kind":"graph","max_nodes":1,"max_edges":0,"values":[0],"steps":[511]}' ;;
                predicate-graph-capacity)
                    sed 's/vec_try_reserve(\&mut out, 1)/vec_try_reserve(\&mut out, 0)/' "$original/$source" > "input/$source"
                    reject K0201 vec_push "$@"
                    return ;;
                *) fail ;;
            esac
            if cmp -s "$original/$source" "input/$source"; then fail; fi
            reject K0603 'executable Core differs' "$@"
            printf '%s\n' "$domain" > input/domain.json
            scope=domain.json
            reject K0603 'equivalence counterexample' "$@"
            return ;;
        *) fail ;;
    esac
    cp -R input/src before
    fit "$@"
    [ "$status" = 0 ] || fail
    cmp "$original/Kamotsu.toml" "$out/Kamotsu.toml"
    cmp "input/src/$module.spec.mkt" "$out/src/$module.spec.mkt"
    diff -r before input/src
    mv input offline
    "$driver" --package "$out" --message-format json learn --check-equivalence >replay 2>errors || fail
    reader=$mode
    case "$variant" in fallible|cyclic|rising|bit) reader=$variant ;; esac
    "$tmp/check" "$reader" events "$out/learn.json" replay "$shape" "$scope" "$item" "$target" >changed || fail
    case "$name" in
        sequence-graph-fallible|stop-graph-cyclic) allocation "$variant" ;;
        predicate-graph-symbolic) allocation predicate ;;
    esac
    case "$name" in
        *-symbolic|stop-*-finite|stream-*-finite) [ -s changed ] || fail ;;
        *) [ ! -s changed ] || fail ;;
    esac
    if [ -s changed ]; then
        mv changed "$out/learn.json"
        status=0
        "$driver" --package "$out" --message-format json learn --check-equivalence >replay 2>errors || status=$?
        [ "$status" = 1 ] && "$tmp/check" refused replay K0603 'proof differs from recomputation' || fail
    fi
    case "$name" in predicate-*-symbolic)
        mv offline input
        out=$PWD/strict
        scope=all
        reject K0603 'executable Core differs' "$@" ;;
    esac
}
for name do
    mode=${name%%-*}
    rest=${name#*-}
    shape=${rest%%-*}
    variant=${rest#*-}
    case "$mode" in stream|stop|sequence|predicate) ;; *) exit 2 ;; esac
    case "$variant" in finite|symbolic|bad|capacity|fallible|cyclic|rising|capped|bit) ;; *) exit 2 ;; esac
    case "$shape" in
        graph) module=flow; item=flow::incoming; target=flow::amounts; width=1 ;;
        tree) module=tree; item=tree::labels; target=tree::both; width=2 ;;
        switch) module=handoff; item=handoff::play; target=handoff::preview; width=1 ;;
        *) exit 2 ;;
    esac
    if [ "$shape" = tree ]; then run --architecture fold
    else run --architecture gnn --hops 1; fi
    echo "$name passed"
done
