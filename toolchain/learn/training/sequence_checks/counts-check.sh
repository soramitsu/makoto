#!/bin/sh
# Exercise learned counts, the generated loops and the original proof domains.
set -eu
[ "$#" -ge 2 ] || { echo 'usage: counts-check.sh SEED KAMOTSU [CASE ...]' >&2; exit 2; }
absolute() { case "$1" in /*) printf '%s\n' "$1" ;; *) printf '%s\n' "$PWD/$1" ;; esac; }
seed=$(absolute "$1")
driver=$(absolute "$2")
compiler=$(dirname "$driver")/makotoc
shift 2
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-counts.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$tmp/home" "$tmp/work"
export LC_ALL=C HOME="$tmp/home" TMPDIR="$tmp/work" XDG_CACHE_HOME="$tmp/cache" ELAN_HOME="$tmp/no-elan"
export OPTIMIZE=${OPTIMIZE:--O0} KAMOTSU_EVIDENCE_CACHE=off
sh "$here/reader-build.sh" "$seed" "$tmp/check"
sh "$here/../../structured_command/packages.sh" "$tmp/fixtures"
cd "$tmp"
fail() {
    echo "count check failed for $name $selection" >&2
    for f in events replay log; do
        if [ -f "$f" ]; then tail -n 8 "$f" | cut -c1-350 >&2; fi
    done
    exit 1
}
learn() {
    (cd "$input" && "$driver" --package "$PWD" --message-format json learn "$@" --out "$out") >events 2>log
}
positive() {
    if [ "$name" = stream-count ]; then
        module=tree
        set -- --architecture fold
    else
        module=flow
        set -- --architecture gnn --hops 1
    fi
    item=$module::exact
    target=$module::preview
    for selection in native static; do
        out=$tmp/$name-$selection
        learn --item "$item" --as "$target" "$@" --hidden-width 1 --output-length sequence \
            --inputs inputs.json --max-error 0 --selection "$selection" --prove-equivalent domain.json || fail
        cmp "$input/src/$module.spec.mkt" "$out/src/$module.spec.mkt"
        if grep -E 'learnfold|learnpool' "$out/src/$module.mkt"; then fail; fi
        mv "$input" offline
        "$driver" --package "$out" --message-format json learn --check-equivalence >replay 2>log || fail
        ./check counts events "$out/learn.json" replay "$name" "$selection" "$item" "$target" || fail
        mv offline "$input"
        echo "$name $selection and replay passed"
    done
    if [ "$name" = stream-count ]; then
        out=$tmp/stream-count-native
        # Inspect the library translation of the same Core the interpreter
        # runs. Only the teacher and raw sum should descend into the tree.
        "$compiler" emit-core "$out" >tree.core 2>log || fail
        emit=$(dirname "$driver")/../libexec/makoto/core-emit-c
        # The heap-owning functions must remain internal. As in the
        # original main wrapper, there are no public C entry points.
        if "$emit" tree.core --library --release --module tree >invalid.c 2>log; then fail; fi
        grep -Fq 'error[C0722]' log || fail
        "$emit" tree.core --library --release --module main >tree.c 2>log || fail
        [ "$(grep -o 'mk_descend:' tree.c | wc -l)" -eq 2 ] || fail
        sh "$here/../../proof_command/core-build.sh" "$seed" "$here/count_test.mkt" "$tmp/deep"
        ./deep tree.core || fail
        echo 'Both traversals and all 16,387 output bytes passed'
    fi
}
[ "$#" != 0 ] || set -- stream-graph count-sum count-edges stream-count
for name do
    input=$tmp/fixtures/$name
    case "$name" in
        stream-graph)
            out=$tmp/refused
            for selection in bad0 bad1 bad2 bad3 bad4; do
                code=0
                learn --item flow::incoming --as flow::amounts --architecture gnn \
                    --output-length stream --max-error 0 --inputs "$selection.json" || code=$?
                [ "$code" = 1 ] && [ ! -e "$out" ] && [ ! -L "$out" ] || fail
                ./check refused events K0603 steps || fail
            done
            echo 'Five unusable horizons refused before publication' ;;
        count-sum|count-edges|stream-count) positive ;;
        *) echo "unknown case $name" >&2; exit 2 ;;
    esac
done
