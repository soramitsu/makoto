#!/bin/sh
# Check the inferred context width, signatures and proof of external guards.
set -eu
[ "$#" = 2 ] || { echo 'usage: guards-check.sh SEED KAMOTSU' >&2; exit 2; }
absolute() { case "$1" in /*) printf '%s\n' "$1" ;; *) printf '%s\n' "$PWD/$1" ;; esac; }
seed=$(absolute "$1")
driver=$(absolute "$2")
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../../.." && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-guards.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$tmp/home" "$tmp/work" "$tmp/graph" "$tmp/tree"
export LC_ALL=C HOME="$tmp/home" TMPDIR="$tmp/work" XDG_CACHE_HOME="$tmp/cache" ELAN_HOME="$tmp/no-elan"
export OPTIMIZE=${OPTIMIZE:--O0} KAMOTSU_EVIDENCE_CACHE=off
sh "$here/reader-build.sh" "$seed" "$tmp/check"
cd "$tmp"
packages=$here/../../graph_command/packages
source=$root/examples/learn-custom-stop
cp -R "$source/Kamotsu.toml" "$source/src" "$source/inputs.json" graph/
cp -R "$packages/guards" bad
cp "$source/inputs.json" bad/
cp -R "$packages/tree-custom/src" "$root/examples/learn-predicate-tree/Kamotsu.toml" \
    "$root/examples/learn-predicate-tree/inputs.json" tree/

fail() {
    echo "guard check failed for $1" >&2
    tail -n 3 events log | cut -c1-340 >&2
    exit 1
}
learn() {
    input=$1
    shift
    (cd "$input" && "$driver" --package "$PWD" --message-format json learn \
        --item "$item" --as "$target" --max-error 0 --inputs inputs.json --out "$out" "$@") > events 2>log
}
item=flow::incoming
target=flow::amounts
out=$tmp/rejected
reject() {
    reason=$1
    shift
    code=0
    learn bad --architecture gnn --hops 1 --stop-predicate "$@" || code=$?
    [ "$code" = 1 ] && [ ! -e "$out" ] && [ ! -L "$out" ] || fail "$reason"
    ./check refused events K0603 "$reason" || fail "$reason"
}
reject 'unknown stop predicate' flow::missing
reject 'target module' wrong::halt
reject 'usize position' flow::bad
reject 'pure total function' flow::effectful
reject 'no graph model fits' flow::early
reject 'requires --hidden-width 1' flow::halt --hidden-width 2
echo 'Six invalid stop predicates refused before publication'
for shape in graph tree; do
    out=$tmp/$shape-out
    if [ "$shape" = graph ]; then
        scope=all
        set -- --architecture gnn --hops 1 --stop-predicate flow::halt
    else
        item=tree::labels
        target=tree::both
        scope=all-success
        set -- --architecture fold --output-length predicate --stop-predicate tree::finished
    fi
    learn "$shape" --selection native --prove-equivalent "$scope" "$@" || fail "$shape"
    cmp "$shape/Kamotsu.toml" "$out/Kamotsu.toml"
    cmp "$shape/src/${item%%::*}.spec.mkt" "$out/src/${item%%::*}.spec.mkt"
    mv "$shape" "$shape-offline"
    "$driver" --package "$out" --message-format json learn --check-equivalence >replay 2>log || fail "$shape"
    ./check guard events "$out/learn.json" replay "$shape" "$scope" "$item" "$target" || fail "$shape"
    echo "$shape guard and replay passed"
done
"$(dirname "$driver")/makotoc" emit-core "$tmp/graph-out" >graph.core 2>log || fail graph
sh "$here/../../proof_command/core-build.sh" "$seed" "$here/guard_test.mkt" "$tmp/guard"
./guard graph.core
echo 'Missing arguments refused and all five positions verified'
