#!/bin/sh
# Stand in for the Windows programs that the scheduler probe runs. The
# process host tests link this file under each program's name. The model
# replays the published expectations, so it says nothing about Windows.
# A MODEL_ variable selects one wrong result.
set -eu
: "${MODEL:?}"
name=${0##*/}
log() { { printf '%s' "$name"; printf ' %s' "$@"; echo; } >>"$MODEL/log"; }
if [ "$name" = "${MODEL_FAILURE:-}" ]; then echo 'modeled failure' >&2; exit 1; fi
case $name in
    uname) echo MINGW64_NT-10.0-26100 ;;
    cygpath) test "$#" = 2; test "$1" = -m; printf '%s\n' "$2" ;;
    cmd.exe) log "$@"; test "$*" = '/d /c mklink /J junction real'; ln -s real junction ;;
    clang.exe)
        set -- "$@" ''
        while [ "$#" -gt 1 ]; do
            if [ "$1" = -o ]; then output=$2; fi
            case $1 in *.c|*.S) source=${1##*/} ;; esac
            shift
        done
        log "$source" "$output"
        : >"$output" ;;
    lld-link.exe)
        for argument; do case $argument in /out:*) output=${argument#/out:} ;; esac; done
        log "$1" "$output"
        case $output in *.exe) ln -s "$MODEL/bin/model" "$output" ;; *) : >"$output" ;; esac ;;
    observer.exe)
        case $1 in
            native) test "$2" = "$MODEL_MACHINE" ;;
            status)
                shift
                "$@" >"$MODEL/status"
                cat "$MODEL/status" ;;
            each)
                while IFS= read -r path; do "$2" "$path" "$3" </dev/null; done ;;
        esac ;;
    scheduler.exe)
        case $# in
            0) cat "$MODEL/${MODEL_HISTORY:-valid0}" ;;
            1)
                jq -r --argjson step "$1" '.[$step]|to_entries[]|"\(.key) \(.value|map(tostring)|join(" "))"' "$MODEL/files" |
                    while read -r file bytes; do
                        for byte in $bytes; do printf %b "\\0$(printf %o "$byte")"; done >"d/$file"
                    done
                case $1 in 4|5|9) if [ "$1" != "${MODEL_COPY:-}" ]; then ln -f d/live d/tmp; fi ;; esac
                if [ "$1" = "${MODEL_EXTRA:-}" ]; then : >d/.more; fi
                if [ "$1" = "${MODEL_FOLDER:-}" ]; then mkdir d/.more; fi
                echo $((20000+$1+${MODEL_OFFSET:-0})) ;;
            2)
                test "$2" = walk
                test "$(cat "$(printf 'real/\351\233\252')")" = makoto
                test -L junction
                base=$(pwd -P)
                separated=$(printf '%s/real/\351\233\252' "$base" | tr / "\134")
                jq -cn --arg base "$base" --arg native "$separated" '{mode:"walk",base:$base,native:$native}' >"$MODEL/request"
                "$MAKOTO_IO_EXPECTATIONS" "$MODEL/request" >"$MODEL/plan"
                jq --arg path "$1" --argjson offset "${MODEL_WALK:-0}" \
                    'map(select(.[0]==$path))[0]|100000+(.[1]+125)*256+.[2]+125+$offset' "$MODEL/plan" ;;
        esac ;;
    *) echo "unknown modeled program $name" >&2; exit 1 ;;
esac
