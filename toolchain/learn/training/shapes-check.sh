#!/bin/sh
# Compare competing native implementations of the same model.
set -eu
[ "$#" -ge 2 ] || { echo 'usage: shapes-check.sh SEED KAMOTSU [CASE ...]' >&2; exit 2; }
absolute() { case "$1" in /*) printf '%s\n' "$1" ;; *) printf '%s\n' "$PWD/$1" ;; esac; }
seed=$(absolute "$1")
driver=$(absolute "$2")
shift 2
if [ "$#" -eq 0 ]; then set -- static window tone history tree drops paths relay list; fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-shapes-command.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
mkdir "$tmp/home" "$tmp/work" "$tmp/empty"
export LC_ALL=C HOME="$tmp/home" TMPDIR="$tmp/work" XDG_CACHE_HOME="$tmp/cache" ELAN_HOME="$tmp/no-elan"
export OPTIMIZE=${OPTIMIZE:--O0} KAMOTSU_EVIDENCE_CACHE=off
cd "$here/../../.."
sh "$here/shapes-build.sh" "$seed" "$tmp/check"
root=$(pwd -P)
cd "$tmp"
fail() {
    echo "shape case $name failed" >&2
    tail -4 log >&2
    tail -2 events | cut -c1-350 >&2
    exit 1
}
learn() {
    "$driver" --package "$input" --message-format json learn --item "$item" --as "$target" \
        --out "$out" "$@" >events 2>log
}
for name do
    case "$name" in
        static) pkg=learn-shapes; module=samples; teacher=energy ;;
        window) pkg=learn-recursive; module=window; teacher=drift ;;
        tone) pkg=learn; module=tone; teacher=exact ;;
        history) pkg=learn-recursive; module=history; teacher=score ;;
        tree) pkg=learn-tree; module=tree; teacher=score ;;
        drops) pkg=learn-shapes; module=samples; teacher=drops ;;
        paths) pkg=learn-graph; module=paths; teacher=signal ;;
        list) pkg=list; module=list; teacher=length ;;
        relay) pkg=learn-relay; module=relay; teacher=signal ;;
        *) echo "unknown case $name" >&2; exit 2 ;;
    esac
    input=$tmp/$name-input
    out=$tmp/$name-output
    source=$root/examples/$pkg
    if [ "$name" = list ]; then
        source=$here/../graph_command/packages/list
    elif [ "$name" = drops ]; then
        mkdir -p drops/src
        cp "$source/Kamotsu.toml" drops/
        cp "$source"/src/* drops/src/
        cp "$here/../dynamic/fixtures/samples.mkt" "$here/../dynamic/fixtures/samples.spec.mkt" drops/src/
        cp "$here/../dynamic/fixtures/inputs.json" drops/
        source=$tmp/drops
    fi
    mkdir "$input"
    cp -R "$source/Kamotsu.toml" "$source/src" "$input/"
    item=$module::$teacher
    target=$module::preview
    case "$name" in
        static)
            cp "$root/examples/$pkg/sequences.json" "$input/"
            status=0
            ( PATH="$tmp/empty" learn --max-error 0 --inputs "$input/sequences.json" --architecture affine --selection native ) || status=$?
            [ "$status" = 3 ] && ./check refused events || fail
            [ ! -e "$out" ] && [ ! -L "$out" ] || fail
            ( PATH="$tmp/empty" learn --max-error 0 --inputs "$input/sequences.json" --architecture affine --selection static ) || fail ;;
        list)
            printf '%s\n' '[{"tail":null},{"tail":{"tail":null}},{"tail":{"tail":{"tail":null}}},{"tail":{"tail":{"tail":{"tail":null}}}}]' >lists.json
            learn --inputs "$tmp/lists.json" --architecture fold --max-error 0 --optimize size || fail ;;
        tone) learn --max-error 1 --architecture auto --selection native || fail ;;
        drops)
            cp "$source/inputs.json" "$input/"
            learn --inputs "$input/inputs.json" --max-error 0 --selection static --architecture fold || fail ;;
        paths|relay)
            if [ "$name" = paths ]; then depth=2; architecture=auto; unseen=gr-two; count=10
            else depth=4; architecture=gnn; unseen=relay-4; count=2; fi
            cp "$source/graphs.json" "$input/"
            status=0
            learn --max-error 0 --inputs "$input/graphs.json" --architecture gnn --hops "$((depth-1))" || status=$?
            [ "$status" = 1 ] && ./check refused events || fail
            [ ! -e "$out" ] && [ ! -L "$out" ] || fail
            learn --max-error 0 --inputs "$input/graphs.json" --architecture "$architecture" --hops "$depth" || fail ;;
        window) learn --max-error 0 --architecture affine --samples 256 || fail ;;
        history|tree)
            if [ "$name" = tree ]; then data=trees.json; else data=histories.json; fi
            cp "$root/examples/$pkg/$data" "$input/"
            learn --max-error 0 --architecture affine --inputs "$input/$data" || fail ;;
    esac
    ./check "$name" events "$out/learn.json" "$item" "$target" || fail
    diff -r "$source/src" "$input/src"
    cmp "$input/src/$module.spec.mkt" "$out/src/$module.spec.mkt"
    if [ "$name" = drops ]; then
        ./check ordered-examples > unseen
        [ "$(grep -c '^example preview(' unseen)" = 4 ] || fail
        cat unseen >> "$out/src/samples.spec.mkt"
        "$driver" --package "$out" test >log 2>&1 || fail
    elif [ "$name" = list ]; then
        "$driver" --package "$out" --message-format json test --native >events 2>log || fail
        ./check six-edges events || fail
    elif [ "$name" = window ]; then
        if grep -Fq 'while ' "$out/src/window.mkt"; then fail; fi
        # Check unseen calls only after comparing the published contract.
        cat >>"$out/src/window.spec.mkt" <<'EXAMPLES'

example preview([]) admits 0;
example preview([-124]) admits 0;
example preview([-128, 0, 127]) admits 255;
example preview([127, 3, 2, -128]) admits -255;
EXAMPLES
        "$driver" --package "$out" test >log 2>&1 || fail
    elif [ "$name" != static ]; then
        "$driver" --package "$out" test --native >log 2>&1 || fail
        case "$name" in paths|relay)
            sh "$here/../structured_command/unseen.sh" "$unseen" > unseen
            [ "$(grep -c '^example preview(' unseen)" = "$count" ] || fail
            printf '\n' >> "$out/src/$module.spec.mkt"
            cat unseen >> "$out/src/$module.spec.mkt"
            "$driver" --package "$out" test >log 2>&1 || fail ;;
        esac
    fi
    echo "$name passed"
done
