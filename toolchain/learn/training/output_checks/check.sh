#!/bin/sh
# Publish each native-selected model in a private package. Test its actual
# Core, including values too deep for examples embedded in the source.
set -eu
[ "$#" -ge 2 ] || { echo 'usage: check.sh SEED KAMOTSU [CASE ...]' >&2; exit 2; }
absolute() { case "$1" in /*) printf '%s\n' "$1" ;; *) printf '%s\n' "$PWD/$1" ;; esac; }
seed=$(absolute "$1")
driver=$(absolute "$2")
compiler=$(dirname "$driver")/makotoc
shift 2
if [ "$#" = 0 ]; then set -- at nodes incoming hidden owned-nodes owned-incoming root each both fallible record; fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
examples=$(CDPATH='' cd "$here/../../../../examples" && pwd -P)
fixtures=$here/../../structured_command/cases
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-outputs.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$tmp/home" "$tmp/work" "$tmp/cache"
export LC_ALL=C HOME="$tmp/home" TMPDIR="$tmp/work" XDG_CACHE_HOME="$tmp/cache" ELAN_HOME="$tmp/no-elan"
export KAMOTSU_EVIDENCE_CACHE=off
sh "$here/build.sh" "$seed" "$tmp/report" "$tmp/replay"

fail() {
    echo "output case $name failed at $1" >&2
    tail -n 3 events errors | cut -c1-400 >&2
    if [ -f core-errors ]; then tail -n 3 core-errors | cut -c1-400 >&2; fi
    exit 1
}
learn() {
    "$driver" --package "$PWD/input" --message-format json learn --item "$item" --as "$target" \
        --architecture "$arch" --max-error 0 --selection native "$@" --out "$out" > events 2> errors
}
run() {
    module=flow
    arch=gnn
    case "$name" in
        at|nodes|incoming) pkg=outputs ;;
        owned-nodes|owned-incoming|fallible) pkg=variable-graph ;;
        hidden) pkg=hidden-fold; module=tree; arch=fold ;;
        root|each|both|record) pkg=tree-outputs; module=tree; arch=fold ;;
        *) echo "unknown output case $name" >&2; exit 2 ;;
    esac
    mkdir "$tmp/$name"
    cd "$tmp/$name"
    mkdir input
    cp -R "$examples/learn-$pkg/Kamotsu.toml" "$examples/learn-$pkg/src" input/
    out=$PWD/model
    if [ "$module" = tree ]; then cp "$examples/learn-hidden-fold/trees.json" input/; fi
    case "$name" in
        at)
            item=flow::at; target=flow::preview
            cp "$examples/learn-hidden/graphs.json" input/
            set -- --hops 2 --inputs "$PWD/input/graphs.json" ;;
        nodes|owned-nodes)
            item=flow::nodes; target=flow::all
            cp "$examples/learn-outputs/nodes.json" input/
            set -- --hops 2 --inputs "$PWD/input/nodes.json" ;;
        incoming|owned-incoming)
            item=flow::incoming; target=flow::amounts
            if [ "$name" = incoming ]; then set -- --hops 2 --samples 24
            else set -- --hops 1 --samples 32; fi ;;
        fallible)
            item=flow::exact; target=flow::preview
            cp "$fixtures"/fallible/*.mkt input/src/
            set -- --hops 1 --samples 20 ;;
        hidden)
            item=tree::score; target=tree::preview
            rc=0
            learn --inputs "$PWD/input/trees.json" --hidden-width 1 || rc=$?
            [ "$rc" = 1 ] && "$tmp/report" refused events || fail 'narrow fold'
            [ ! -e "$out" ] && [ ! -L "$out" ] || fail 'narrow fold published a package'
            set -- --inputs "$PWD/input/trees.json" --hidden-width auto ;;
        root|each|both|record)
            width=2
            case "$name" in
                each) item=tree::scores; target=tree::each ;;
                both) item=tree::labels; target=tree::both ;;
                root|record) item=tree::totals; target=tree::root ;;
            esac
            if [ "$name" = record ]; then
                width=4
                for file in tree.mkt tree.spec.mkt; do
                    sed '/^pub fn totals/,$d' "$examples/learn-tree-outputs/src/$file" > "input/src/$file"
                    cat "$fixtures/tree-record/$file" >> "input/src/$file"
                done
            fi
            set -- --inputs "$PWD/input/trees.json" --hidden-width "$width" ;;
    esac
    cp -R input/src original
    learn "$@" || fail training
    diff -r original input/src
    cmp "original/$module.spec.mkt" "$out/src/$module.spec.mkt"
    "$tmp/report" "$name" events "$out/learn.json" "$item" "$target" || fail report
    mv "$out/learn.json" report.json
    "$compiler" emit-core "$out" > core 2> core-errors || fail 'published Core'
    "$tmp/replay" "$name" core "$target" || fail 'interpreter'
    echo "$name passed"
}
for name do run; done
