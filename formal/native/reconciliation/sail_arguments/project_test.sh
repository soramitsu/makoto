#!/bin/sh
# project.sh calls four programs 33 times. Replace one call at a time by a
# program that ends with status 0 and writes nothing, or by one that fails.
# Neither gives an answer, so project.sh has to stop at that call. All
# programs are stand-ins.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
[ "$#" = 0 ] || { echo 'usage: project_test.sh' >&2; exit 2; }
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
finished=
temporary=$(mktemp -d)
temporary=$(CDPATH='' cd -- "$temporary" && pwd -P)
trap 'status=$?; rm -rf "$temporary"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
cd "$temporary"
cat >stand-in <<'EOF'
#!/bin/sh
# The files `at` and `kind` name the call to replace and how.
name=${0##*/}
echo "$name $1" >>"$TRIAL/calls"
number=0
while read -r _; do number=$((number+1)); done <"$TRIAL/calls"
read -r at <"$TRIAL/at"
if [ "$number" = "$at" ]; then
    read -r kind <"$TRIAL/kind"
    case $kind in
        silent) exit 0 ;;
        failing) echo 'stand-in failure' >&2; exit 1 ;;
    esac
fi
if [ "$1" != select ]; then echo "$name $1"; exit 0; fi
for group in Reserved DataProcImm BranchExcSys LoadStore DataProcReg DataProcFPSIMD; do
    echo "$group" >"$5/$group.c"
done
EOF
chmod +x stand-in
names='sail_masks sail_arguments hidden_graph decoder_controls'
for name in $names; do ln -s stand-in "$name"; done
SAIL_MASKS=$PWD/sail_masks SAIL_ARGUMENTS=$PWD/sail_arguments
HIDDEN_GRAPH=$PWD/hidden_graph DECODER_CONTROLS=$PWD/decoder_controls TRIAL=$PWD
export SAIL_MASKS SAIL_ARGUMENTS HIDDEN_GRAPH DECODER_CONTROLS TRIAL
run() {
    rm -rf folder
    mkdir folder
    echo source >folder/instrs64.sail
    echo model >folder/armv9.c
    : >calls
    status=0
    "$shell" "$here/project.sh" "$PWD/folder" "$1" >said 2>why || status=$?
}
shells=sh
if command -v bash >/dev/null; then shells='sh bash'; fi
trials=0
echo none >kind
for shell in $shells; do
    # The dialect only reaches the arguments. Both make the same calls.
    for dialect in 1 0; do
        echo 0 >at
        run "$dialect"
        [ "$status" = 0 ] && [ ! -s said ] && [ ! -s why ] || { cat why >&2; exit 1; }
        [ "$(grep -c '' calls)" = 33 ]
        for name in $names; do grep -q "^$name " calls; done
        for group in Reserved DataProcFPSIMD; do [ -s "folder/Sail$group.lean" ]; done
    done
    cp calls all
    for kind in silent failing; do
        echo "$kind" >kind
        at=0
        while read -r name mode; do
            at=$((at+1))
            echo "$at" >at
            run 0
            if [ "$kind" = silent ]; then text="no answer from $name"; else text='stand-in failure'; fi
            [ "$status" = 1 ] && [ ! -s said ] && [ "$(cat why)" = "$text" ] &&
                [ "$(grep -c '' calls)" = "$at" ] || {
                echo "$shell passed the $kind call $at: $name $mode, status $status" >&2
                cat why >&2
                exit 1
            }
            trials=$((trials+1))
        done <all
    done
done
[ "$trials" != 0 ]
echo "stopped at $trials replaced calls"
finished=yes
