#!/bin/sh
# Check the package tool against recorded transcripts.
#   check.sh [COMPILER [PART ...]]    (default target/toolchain/makoto-seed)
#   check.sh --program FILE [PART ...]
#   check.sh --record FILE [PART ...]
# A part is a script in tests/ that builds packages and runs commands on
# them. Its transcript has the exit status, both outputs and the files that
# the commands wrote, and must equal the .txt file beside it. Parts are
# independent. JOBS of them run side by side (default 4).
#
# The transcripts come from kamotsu of revision 48cecfbf, not from this
# program. tests/corrections.awk lists the lines that differ from it on
# purpose, with the reason of each. tests/help.txt is the help in
# crates/kamotsu/src/main.rs, which is newer than that revision.
# --record prints what FILE does instead, for a comparison with a reference.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../.." && pwd -P)
fail() { echo "check.sh: $*" >&2; exit 1; }
absolute() { echo "$(CDPATH='' cd "$(dirname "$1")" && pwd -P)/$(basename "$1")"; }

# One part. `tool`, `work` and `log` are for tests/lib.sh.
part() { # MODE PROGRAM NAME
    [ -f "$here/tests/$3.sh" ] || fail "no part $3"
    tmp=$(mktemp -d "${TMPDIR:-/tmp}/kamotsu-check.XXXXXXXX")
    tmp=$(CDPATH='' cd "$tmp" && pwd -P)
    trap 'chmod -R u+rwx "$tmp"; rm -rf "$tmp"' EXIT
    trap 'exit 1' HUP INT TERM
    mkdir "$tmp/w" "$tmp/log" "$tmp/home"
    for name in $(env | sed -n 's/^\(GIT_[A-Z_]*\)=.*/\1/p; s/^\(KAMOTSU_[A-Z_]*\)=.*/\1/p; s/^\(MAKOTO_[A-Z_]*\)=.*/\1/p'); do unset "$name"; done
    elan=${ELAN_HOME:-$HOME/.elan}
    export elan
    unset ELAN_HOME
    # No program here may reach the witness store of the user.
    export XDG_CACHE_HOME="${tmp:?}/home/cache"
    export HOME="$tmp/home" KAMOTSU_JOBS=2 KAMOTSU_EVIDENCE_CACHE=off LC_ALL=C TZ=UTC
    export GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null GIT_TERMINAL_PROMPT=0
    umask 022
    (cd "$tmp/w" && tool=$2 work=$tmp/w log=$tmp/log tests=$here/tests && export tool work log tests && sh "$here/tests/$3.sh") ||
        fail "$3: a step of the script failed"
    awk -v logs="$tmp/log/" -v work="$tmp/w" -v home="$tmp/home" \
        -f "$here/tests/transcript.awk" "$tmp/log/index" > "$tmp/got"
    if [ "$1" = record ]; then cat "$tmp/got"; return; fi
    diff "$here/tests/$3.txt" "$tmp/got" >&2 || fail "$3 differs"
    echo "commands $3: $(grep -c '^\$ ' "$tmp/got") commands"
}

case "${1:-}" in
    --part) shift; part "$@"; exit ;;
    --program|--record)
        mode=${1#--}
        program=$(absolute "$2")
        shift 2 ;;
    *)
        mode=check
        compiler=${1:-$root/target/toolchain/makoto-seed}
        [ "$#" -eq 0 ] || shift
        built=$(mktemp -d "${TMPDIR:-/tmp}/kamotsu-program.XXXXXXXX")
        trap 'rm -rf "$built"' EXIT
        trap 'exit 1' HUP INT TERM
        program=$built/kamotsu
        sh "$here/build.sh" "$compiler" "$program" ;;
esac
if [ "$#" -eq 0 ]; then
    for path in "$here"/tests/*.sh; do
        name=$(basename "$path" .sh)
        case "$name" in
            lib) ;;
            compiled) [ "$mode" = record ] || echo "commands compiled: not run, because the package tool does not compile yet" ;;
            *) set -- "$@" "$name" ;;
        esac
    done
fi
if [ "$#" -eq 1 ]; then sh "$here/check.sh" --part "$mode" "$program" "$1"
else printf '%s\n' "$@" | xargs -n 1 -P "${JOBS:-4}" sh "$here/check.sh" --part "$mode" "$program"; fi
