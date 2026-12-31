#!/bin/sh
# Bind one Windows release to its receipt, or a fresh interpreter run to
# its Core identity. The release scripts call these on a Windows host.
set -eu
win=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
. "$win/host/common.sh"
. "$win/host/receipt.sh"
usage="usage: $program digest KIND FILE
       $program check PACKAGE ARGUMENT...
       $program bind NAME COUNT ARCH IMAGE OFUDA VERDICT
       $program reference KAMOTSU PACKAGE CORE STATUS <INPUT"
command=${1:-}
if [ "$#" -gt 0 ]; then shift; fi
case $command in
    digest)
        [ "$#" = 2 ] || refuse_usage 'expected KIND FILE'
        digest "$1" "$2" ;;
    check)
        [ "$#" -ge 1 ] || refuse_usage 'expected PACKAGE'
        case $1 in ''|*[!a-z_]*) die 'expected a checker under formal/native/windows' ;; esac
        [ -f "$win/$1/Kamotsu.toml" ] || die 'expected a checker under formal/native/windows'
        check "$work/result" "$@"
        cat "$work/result" ;;
    bind)
        [ "$#" = 6 ] || refuse_usage 'expected NAME COUNT ARCH IMAGE OFUDA VERDICT'
        bind_release bind "$work/result" "$@"
        cat "$work/result" ;;
    reference)
        # Write the interpreter's output and the program's own exit status
        # separately, so that status 1 cannot be mistaken for a refusal.
        [ "$#" = 4 ] || refuse_usage 'expected KAMOTSU PACKAGE CORE STATUS'
        cat >"$work/input"
        interpret "$(realpath "$1")" "$(realpath "$2")" "$3" "$work/input" "$work/result"
        printf '%s\n' "$reference_status" >"$4"
        cat "$work/result" ;;
    *) refuse_usage "invalid command: $command" ;;
esac
finished=yes
