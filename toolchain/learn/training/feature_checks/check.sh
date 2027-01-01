#!/bin/sh
# Exercise the installed command from fitting through publication and tests.
# Usage: check.sh SEED KAMOTSU [generated relay invalid features relays walks balance]
set -eu
[ "$#" -ge 2 ] || { echo 'usage: check.sh SEED KAMOTSU [CASE ...]' >&2; exit 2; }
absolute() { case "$1" in /*) printf '%s\n' "$1" ;; *) printf '%s\n' "$PWD/$1" ;; esac; }
seed=$(absolute "$1")
driver=$(absolute "$2")
shift 2
if [ "$#" = 0 ]; then set -- generated relay invalid features relays walks balance; fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../../.." && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-features.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
mkdir "$tmp/home" "$tmp/cache" "$tmp/work"
export LC_ALL=C HOME="$tmp/home" XDG_CACHE_HOME="$tmp/cache" TMPDIR="$tmp/work" ELAN_HOME="$tmp/no-elan"
export OPTIMIZE=${OPTIMIZE:--O0} KAMOTSU_EVIDENCE_CACHE=off
sh "$here/build.sh" "$seed" "$tmp/check"
cd "$tmp"

fail() {
    echo "feature graph $name failed at $1" >&2
    tail -n 3 events log | cut -c1-450 >&2
    exit 1
}
learn() {
    "$driver" --package "$input" --message-format json learn --item "$item" --as "$target" \
        "$@" --out "$out" > events 2> log
}
graph() {
    learn --architecture "$1" --hops "$2" --inputs "$3" --max-error 0 --selection native
}
reject() {
    result=0
    graph "$1" "$2" "$3" || result=$?
    [ "$result" = 1 ] && ./check refused events "$4" || fail "$5"
    [ ! -e "$out" ] && [ ! -L "$out" ] || fail 'published after rejection'
}

for name do
    module=$name
    hops=2
    architecture=gnn
    case "$name" in
        generated|invalid) pkg=features; module=features ;;
        relay) pkg=relay; added=1 ;;
        features) pkg=features; architecture=auto; added=9 ;;
        relays) pkg=deep-features; hops=8; added=2 ;;
        walks) pkg=deep-graph; hops=8; added=5 ;;
        balance) pkg=hidden; added=5 ;;
        *) echo "unknown case $name" >&2; exit 2 ;;
    esac
    source=$root/examples/learn-$pkg
    input=$tmp/$name-input
    out=$tmp/$name-output
    mkdir "$input"
    cp -R "$source/Kamotsu.toml" "$source/src" "$input/"
    item=$module::signal
    target=$module::preview
    case "$name" in
        generated)
            learn --samples 128 --hops 2 --max-error 0 --selection static || fail training ;;
        invalid)
            for field in uneven overflow missing extra negative endpoint root nodes edges total; do
                ./check invalid "$field" > invalid.json
                reason='graph row 1'
                if [ "$field" = total ]; then reason='total input limit'; fi
                reject auto 2 "$tmp/invalid.json" "$reason" "$field"
            done
            diff -r "$source/src" "$input/src"
            echo 'invalid passed (nine row errors and one total limit)'
            continue ;;
        relay)
            cp "$source/graphs.json" "$input/"
            learn --architecture gnn --hops 4 --hidden-width 3 --selection static \
                --max-error 0 --inputs "$input/graphs.json" || fail training ;;
        *)
            cp "$source/graphs.json" "$input/"
            reject gnn "$((hops-1))" "$input/graphs.json" '--max-error' 'insufficient hops'
            graph "$architecture" "$hops" "$input/graphs.json" || fail training ;;
    esac
    ./check "$name" events "$out/learn.json" "$item" "$target" || fail report
    diff -r "$source/src" "$input/src"
    spec=src/$module.spec.mkt
    cmp "$input/$spec" "$out/$spec"
    if [ "$name" = generated ]; then echo 'generated passed'; continue; fi
    if [ "$name" != relay ]; then
        "$driver" --package "$out" --message-format json test --native > events 2> log || fail native
    fi
    # Keep the published implementation intact. The interpreter checks new
    # examples against the published contract without reading the fit report.
    mv "$out/learn.json" "$name.json"
    previous=$(grep -c '^example ' "$out/$spec")
    printf '\n' >> "$out/$spec"
    cat "$here/unseen/$module.spec.mkt" >> "$out/$spec"
    "$driver" --package "$out" --message-format json test > events 2> log || fail interpreter
    ./check examples events "$module" "$previous" "$added" || fail 'held-out examples'
    echo "$name passed ($added held-out examples)"
done
