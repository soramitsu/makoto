#!/bin/sh
# Run the reader and primitive controls of decode_bodies.sh. Then let one
# reader fail during a changed input in ways that are no refusal. A missing
# program, a signal, a loop that reaches a limit, a silent failure, a text
# that is cut short and a file that cannot be written have to stop the driver.
# So does every program that ends with status 0 and prints nothing.
# Needs jq.
set -eu
# bash clears set -e in command substitutions unless it runs in POSIX mode.
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
readers='body_observations decode_programs reader_checks condition_programs compiler_views'
if [ "$#" != 0 ] && [ "$#" != 1 ]; then
    echo 'usage: decode_body_tests.sh [DIRECTORY]' >&2
    echo "DIRECTORY contains the programs $readers" >&2
    exit 2
fi
tmp=$(mktemp -d)
# sh can end with status 0 at an unset variable. Only a complete run
# sets the marker.
finished=
trap 'status=$?; rm -rf "$tmp"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
DATA=$tmp/data REAL=$tmp/real
export DATA REAL
mkdir "$DATA" "$REAL" "$tmp/bin"
if [ "$#" = 1 ]; then from=$(CDPATH='' cd -- "$1" && pwd); else from=; fi
for name in $readers; do
    if [ -z "$from" ]; then
        mkdir "$tmp/$name"
        cp -R "$here/$name/src" "$here/$name/Kamotsu.toml" "$tmp/$name/"
        "${KAMOTSU:-kamotsu}" --package "$tmp/$name" build >&2
        ln -s "$tmp/$name/target/debug/$name" "$REAL/$name"
    else
        test -x "$from/$name"
        ln -s "$from/$name" "$REAL/$name"
    fi
done

# Every reader is called through this program, which counts the calls.
cat >"$tmp/bin/reader" <<'STUB'
#!/bin/sh
name=$(basename "$0")
echo "$name $1" >>"$DATA/calls"
if [ "$name" = "$(cat "$DATA/mute")" ]; then exit 0; fi
if [ "$(grep -c '' "$DATA/calls")" != "$(cat "$DATA/at")" ]; then exec "$REAL/$name" "$@"; fi
echo "$name $1" >"$DATA/failed"
case $(cat "$DATA/kind") in
    missing) "$DATA/none" "$@"; exit $? ;;
    killed) kill -9 $$ ;;
    looping) ulimit -t 1; while :; do :; done ;;
    silent) exit 1 ;;
    # A program does not see that its output is lost on a full disk.
    short)
        "$REAL/$name" "$@" >"$DATA/whole"
        head -c "$(($(wc -c <"$DATA/whole")/2))" "$DATA/whole" ;;
    # The next request cannot be written over a directory.
    blocked)
        status=0
        "$REAL/$name" "$@" || status=$?
        rm "$2"
        mkdir "$2"
        exit "$status" ;;
esac
STUB
chmod +x "$tmp/bin/reader"
for name in $readers; do ln -s reader "$tmp/bin/$name"; done
BODY_OBSERVATIONS=$tmp/bin/body_observations DECODE_PROGRAMS=$tmp/bin/decode_programs
READER_CHECKS=$tmp/bin/reader_checks CONDITION_PROGRAMS=$tmp/bin/condition_programs
COMPILER_VIEWS=$tmp/bin/compiler_views
export BODY_OBSERVATIONS DECODE_PROGRAMS READER_CHECKS CONDITION_PROGRAMS COMPILER_VIEWS
unset LEAN_BIN MAKOTO_TEST_CORRESPONDENCE MAKOTO_NOFOLD_C MAKOTO_PRIOR

runs=0
run() {
    : >"$DATA/calls"
    rm -f "$DATA/failed"
    status=0
    "$1" "$here/decode_bodies.sh" "--$2-controls" >"$tmp/out" 2>"$tmp/err" || status=$?
    runs=$((runs+1))
}
# The driver stops at the call "NAME MODE" that has the given place among
# the equal ones, and it says so.
stops() {
    mode=$1 kind=$2 call=$3 place=$4 text=$5
    at=$(awk -v call="$call" -v place="$place" '$0 == call && ++n == place {print NR}' "$DATA/$mode")
    test -n "$at"
    echo "$at" >"$DATA/at"
    echo "$kind" >"$DATA/kind"
    for shell in sh bash; do
        run "$shell" "$mode"
        if [ "$status" != 1 ] || [ -s "$tmp/out" ] || [ "$(cat "$DATA/failed")" != "$call" ] ||
            ! grep -Fq -- "$text" "$tmp/err"; then
            echo "$shell took a $kind reader for a refusal of $call" >&2
            cat "$tmp/out" "$tmp/err" >&2
            exit 1
        fi
    done
}
echo 0 >"$DATA/at"
echo none >"$DATA/mute"
for mode in reader primitive; do
    for shell in sh bash; do
        run "$shell" "$mode"
        test "$status" = 0 && test ! -s "$tmp/err" || { cat "$tmp/err" >&2; exit 1; }
        case $mode in
            reader) text='Checked four signed offsets, 30 reader rejections and three file controls.' ;;
            primitive) text='Checked default scope and six synthetic helper edits.' ;;
        esac
        test "$(cat "$tmp/out")" = "$text"
        cp "$DATA/calls" "$DATA/$mode"
    done
done
# A changed decoder, a term, a changed binding, a changed bundle and an
# unreadable file. The first call of paths reads the unedited pair.
stops reader missing 'decode_programs paths' 5 'status 127'
stops reader killed 'body_observations damaged' 4 'status 137'
stops reader looping 'decode_programs term' 1 'failed run of decode_programs'
stops reader silent 'decode_programs paths' 7 'status 1)'
stops reader short 'body_observations damaged' 6 'status 3'
stops reader blocked 'decode_programs paths' 8 'status 3'
stops reader short 'body_observations bindings' 2 'status 3'
stops reader missing 'body_observations with-effects' 3 'status 127'
stops reader killed 'body_observations with-bodies' 6 'status 137'
# A changed primitive, the wrong model and a changed runtime helper.
stops primitive missing 'decode_programs paths' 2 'status 127'
stops primitive short 'body_observations probe' 3 'status 3'
stops primitive killed 'reader_checks nofold' 1 'status 137'
stops primitive missing 'compiler_views mapping' 5 'status 127'
stops primitive looping 'reader_checks runtime' 3 'failed run of helpers'
echo 0 >"$DATA/at"
mute=0
for name in $readers; do
    echo "$name" >"$DATA/mute"
    for mode in reader primitive; do
        grep -q "^$name " "$DATA/$mode" || continue
        for shell in sh bash; do
            run "$shell" "$mode"
            if [ "$status" != 1 ] || [ -s "$tmp/out" ] || [ ! -s "$tmp/err" ]; then
                echo "$shell passed the $mode controls with a silent $name" >&2
                exit 1
            fi
        done
        mute=$((mute+1))
    done
done
test "$mute" = 8
echo "Ran the controls of the body driver $runs times, with 14 failures of a reader and $mute silent programs."
finished=yes
