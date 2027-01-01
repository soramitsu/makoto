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
# purpose, with the reason of each. tests/help.txt is the help of the Rust
# program at revision ffcb95ce7, which is newer.
# --record prints what FILE does instead, for a comparison with a reference.
# A part that cannot show anything about this program says why and does not
# count as passed. `check.sh` ends with status 3 when all others passed.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../.." && pwd -P)
fail() { echo "check.sh: $*" >&2; exit 1; }

# The reference host had at least four online processors. Test the default
# and the fallback for an invalid KAMOTSU_JOBS against the host count.
plan_transcript() {
    case $(uname -s) in
        MINGW*|MSYS*|CYGWIN*) online=$NUMBER_OF_PROCESSORS ;;
        *) online=$(getconf _NPROCESSORS_ONLN) ;;
    esac
    case $online in
        0|-1|undefined) online=1 ;;
        ''|*[!0-9]*) fail "unknown processor count: $online" ;;
    esac
    if [ "$online" -gt 4 ]; then online=4; fi
    default='default: available parallelism, at most 4'
    origin="$default (KAMOTSU_JOBS is not a positive integer)"
    sed -e "s/\"jobs\":{\"origin\":\"$default\",\"value\":4}/\"jobs\":{\"origin\":\"$default\",\"value\":$online}/g" \
        -e "s/^    producer jobs  4  ($origin)$/    producer jobs  $online  ($origin)/" \
        -e "s/\"jobs\":{\"origin\":\"$origin\",\"value\":4}/\"jobs\":{\"origin\":\"$origin\",\"value\":$online}/g" "$1"
}

# The reference machine's five native digests occur in the change notes
# and in a resolved plan. Measure them in a separate release record here.
# Keep the old values supplied by the tests and compare every new value.
native_transcript() ( # PROGRAM TRANSCRIPT
    work=$tmp log=$tmp
    . "$here/tests/lib.sh"
    profile=makoto-linear/3
    package "$tmp/probe" probe -
    "$1" --package "$tmp/probe" plan --release --resolve-tools --emit "$tmp/record.json" \
        > "$tmp/plan" 2> "$tmp/plan.err" || { cat "$tmp/plan.err" >&2; fail 'cannot measure native tools'; }
    hash='sha256:[0-9a-f]\{64\}'
    for key in compiler inspector linker recipe sdk; do
        digest=$(sed -n "s/.*\"$key\":\"\($hash\)\".*/\1/p" "$tmp/record.json")
        [ "${#digest}" -eq 71 ] || fail "missing $key identity in the native record"
        case $key in
            inspector) label='native import inspector' ;;
            recipe) label='native recipe' ;;
            sdk) label=SDK ;;
            *) label=$key ;;
        esac
        printf '%s\n' "s/^\(!    = note: $label: $hash → \)$hash /\1$digest /" >> "$tmp/tools.sed"
        if [ "$key" = recipe ]; then
            printf '%s\n' "s/\"recipe\":{\"digest\":\"$hash\"/\"recipe\":{\"digest\":\"$digest\"/" >> "$tmp/tools.sed"
        fi
    done
    sed -f "$tmp/tools.sed" "$2"
)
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
    code=0
    (cd "$tmp/w" && mode=$1 tool=$2 work=$tmp/w log=$tmp/log tests=$here/tests && export mode tool work log tests && sh "$here/tests/$3.sh") || code=$?
    if [ "$code" = 77 ] && [ -s "$tmp/log/skipped" ]; then
        echo "commands $3: NOT RUN, $(cat "$tmp/log/skipped")" | tee -a "${RESULTS:-/dev/null}"
        return
    fi
    [ "$code" = 0 ] || fail "$3: a step of the script failed"
    build=$("$2" --version | sed -n 's/^.*, build \(sha256:[0-9a-f]*\))$/\1/p')
    [ "${#build}" -eq 71 ] || fail "$2 gives no build with --version"
    awk -v logs="$tmp/log/" -v work="$tmp/w" -v home="$tmp/home" -v build="$build" \
        -f "$here/tests/transcript.awk" "$tmp/log/index" > "$tmp/got"
    if [ "$1" = record ]; then cat "$tmp/got"; return; fi
    expected=$here/tests/$3.txt
    case $3 in
        plan|hostile) plan_transcript "$expected" > "$tmp/expected"; expected=$tmp/expected ;;
        approval|strict) native_transcript "$2" "$expected" > "$tmp/expected"; expected=$tmp/expected ;;
    esac
    diff "$expected" "$tmp/got" >&2 || fail "$3 differs"
    echo "commands $3: $(grep -c '^\$ ' "$tmp/got") commands"
}

case "${1:-}" in --part) shift; part "$@"; exit ;; esac
made=$(mktemp -d "${TMPDIR:-/tmp}/kamotsu-program.XXXXXXXX")
trap 'rm -rf "$made"' EXIT
trap 'exit 1' HUP INT TERM
case "${1:-}" in
    --program|--record)
        mode=${1#--}
        program=$(absolute "$2")
        shift 2 ;;
    *)
        mode=check
        compiler=${1:-$root/target/toolchain/makoto-seed}
        [ "$#" -eq 0 ] || shift
        sh "$root/toolchain/driver/build.sh" "$compiler" "$made/tree"
        program=$made/tree/bin/kamotsu ;;
esac
if [ "$#" -eq 0 ]; then
    for path in "$here"/tests/*.sh; do
        name=$(basename "$path" .sh)
        case "$name" in
            lib|orders) ;;
            *) set -- "$@" "$name" ;;
        esac
    done
fi
export RESULTS="$made/skipped"
if [ "$#" -eq 1 ]; then sh "$here/check.sh" --part "$mode" "$program" "$1"
else printf '%s\n' "$@" | xargs -n 1 -P "${JOBS:-4}" sh "$here/check.sh" --part "$mode" "$program"; fi
[ ! -s "$RESULTS" ] || { [ "$mode" = record ] || exit 3; }
