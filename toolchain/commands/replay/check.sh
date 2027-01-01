#!/bin/sh
# Replay recorded command lines of the retired kamotsu on the package tool.
#   check.sh [COMPILER [PART ...]]    (default target/toolchain/makoto-seed)
#   check.sh --program FILE [PART ...]
#   check.sh --record FILE [PART ...]
# A part is a script in parts/. Its transcript has the exit status, both
# outputs and the files that the commands wrote. It must equal the .txt file
# beside it, except for
#   - what the tool prints differently on purpose: parts/corrections.awk gives
#     the text and the reason,
#   - the commands in known.txt, which must differ until they are mended.
# A command in known.txt that agrees again fails, so that it leaves the list.
# JOBS parts run side by side (default 4). --record prints what FILE does.
#
# The helper functions and the form of a transcript are those of ../tests.
# PROVENANCE names the program that was recorded.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
shared=$root/toolchain/commands/tests
fail() { echo "check.sh: $*" >&2; exit 1; }
absolute() { echo "$(CDPATH='' cd "$(dirname "$1")" && pwd -P)/$(basename "$1")"; }
functions() { sed -n 's/^\([a-z_][a-z_]*\)() *{.*/\1/p' "$@" | LC_ALL=C sort -u; }

# A part that replaces a function which a helper calls can call itself without
# end, so no part may have a function with the name of a helper.
separate() { # NAME
    functions "$shared/lib.sh" "$here/parts/objects.lib" > "$tmp/helpers"
    functions "$here/parts/$1.sh" > "$tmp/own"
    twice=$(LC_ALL=C comm -12 "$tmp/helpers" "$tmp/own" | tr '\n' ' ')
    [ -z "$twice" ] || fail "$1 replaces the helper $twice"
}

part() { # MODE PROGRAM NAME
    [ -s "$here/parts/$3.sh" ] || fail "no part $3"
    [ "$1" = record ] || [ -s "$here/parts/$3.txt" ] || fail "no transcript for the part $3"
    tmp=$(mktemp -d "${TMPDIR:-/tmp}/kamotsu-replay.XXXXXXXX")
    tmp=$(CDPATH='' cd "$tmp" && pwd -P)
    trap 'chmod -R u+rwx "$tmp"; rm -rf "$tmp"' EXIT
    trap 'exit 1' HUP INT TERM
    separate "$3"
    mkdir "$tmp/w" "$tmp/log" "$tmp/home"
    for name in $(env | sed -n 's/^\(GIT_[A-Z_]*\)=.*/\1/p; s/^\(KAMOTSU_[A-Z_]*\)=.*/\1/p; s/^\(MAKOTO_[A-Z_]*\)=.*/\1/p'); do unset "$name"; done
    unset ELAN_HOME
    export HOME="$tmp/home" XDG_CACHE_HOME="$tmp/home/cache" KAMOTSU_EVIDENCE_CACHE=off LC_ALL=C TZ=UTC
    export GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null GIT_TERMINAL_PROMPT=0
    umask 022
    (cd "$tmp/w" && replay=part tool=$2 work=$tmp/w log=$tmp/log tests=$shared shared=$shared parts=$here/parts &&
        export replay tool work log tests shared parts && sh "$here/parts/$3.sh") > "$tmp/said" || fail "$3: a step of the script failed"
    [ ! -s "$tmp/said" ] || fail "$3 prints lines that the transcript does not have: $(sed 1q "$tmp/said")"
    # A step in a subshell does not count for the next one, which would
    # replace its outputs.
    twice=$(awk '$1 != "note" && seen[$2]++ { print $2; exit }' "$tmp/log/index")
    [ -z "$twice" ] || fail "$3 has two steps with the number $twice"
    awk -v numbers=1 -v logs="$tmp/log/" -v work="$tmp/w" -v home="$tmp/home" -f "$shared/transcript.awk" "$tmp/log/index" > "$tmp/got"
    if [ "$1" = record ]; then cat "$tmp/got"; return; fi
    awk -v part="$3" -v system_name="$(uname -s)" -f "$here/parts/corrections.awk" "$here/parts/$3.txt" > "$tmp/expected"
    awk -v part="$3" -f "$here/compare.awk" "$here/known.txt" "$tmp/expected" "$tmp/got" || fail "$3 differs"
}

case "${1:-}" in
    --part) [ "$#" -eq 4 ] || fail "--part is for check.sh itself"; shift; part "$@"; exit ;;
    --program|--record)
        [ "$#" -ge 2 ] || { echo "usage: check.sh [COMPILER | --program FILE | --record FILE] [PART ...]" >&2; exit 2; }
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
        sh "$root/toolchain/commands/build.sh" "$compiler" "$program" ;;
esac
if [ "$#" -eq 0 ]; then
    # Every script has a transcript, every transcript a script, and known.txt
    # names no other part.
    for name in $( { ls "$here/parts" | sed -n 's/\.sh$//p; s/\.txt$//p'; sed -n 's/^\([a-z][a-z]*\) .*/\1/p' "$here/known.txt"; } | LC_ALL=C sort -u); do
        set -- "$@" "$name"
    done
    [ "$#" -gt 0 ] || fail "no parts"
fi
if [ "$#" -eq 1 ]; then sh "$here/check.sh" --part "$mode" "$program" "$1"
else printf '%s\n' "$@" | xargs -n 1 -P "${JOBS:-4}" sh "$here/check.sh" --part "$mode" "$program"; fi
