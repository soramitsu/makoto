# Functions of the packet drivers. Set here, root and work before sourcing
# this file. The caller owns the temporary folder work.
s1=$root/formal/lean/audit/S1
proofs=$root/formal/lean/audit/NativeProof
unset UNZIP UNZIPOPT ZIPINFO ZIPINFOOPT
# shellcheck source=formal/native/reconciliation/json_host.sh
. "$here/json_host.sh"

packet_broken=': line [0-9]+: .*(unbound variable|parameter null or not set|syntax error|unexpected EOF|bad substitution)'

packet_die() { printf '%s\n' "$*" >&2; exit 1; }

# packet_done ends a complete run. An earlier step may have failed where the
# shell ignores it.
packet_done() {
    [ ! -e "$work/broken" ] || packet_die 'an earlier step failed'
    finished=yes
}

# packet_reader PACKAGE: print the path of a native reader. A variable with
# the name of the package in upper case selects an executable. Otherwise
# build it once. Call this before starting jobs that share the reader.
packet_reader() {
    reader=$(printf '%s' "$1" | tr '[:lower:]' '[:upper:]')
    eval "reader=\${$reader:-}"
    if [ -z "$reader" ]; then
        reader=$work/readers/$1/target/debug/$1
        if [ ! -x "$reader" ]; then
            mkdir -p "$work/readers/$1"
            cp -R "$here/$1/src" "$here/$1/Kamotsu.toml" "$work/readers/$1/"
            "${KAMOTSU:-kamotsu}" --package "$work/readers/$1" build >&2
        fi
    fi
    printf '%s\n' "$reader"
}

# packet_record READER ARGUMENTS: run a native reader and print its answer.
# Its refusal is on standard error. A record without the expected shape has
# no other text. A reader that ends without an answer has not read the
# record, whatever its status is.
packet_record() {
    packet_code=0
    packet_text=$(mktemp "$work/refusal.XXXXXXXX")
    packet_said=$(mktemp "$work/answer.XXXXXXXX")
    "$@" >"$packet_said" 2>"$packet_text" || packet_code=$?
    cat "$packet_said" || exit 1
    cat "$packet_text" >&2
    if [ "$packet_code" != 0 ]; then
        [ -s "$packet_text" ] || printf 'malformed record for %s %s\n' "${1##*/}" "$2" >&2
        exit 1
    fi
    [ -s "$packet_said" ] || packet_die "no answer from ${1##*/} $2"
    rm "$packet_text" "$packet_said"
}

# packet_checked READER ARGUMENTS: the same for a request that has nothing
# to print. Its answer is the word ok.
packet_checked() {
    packet_answer=$(packet_record "$@") || exit 1
    [ "$packet_answer" = ok ] || packet_die "no answer from ${1##*/} $2"
}

packet_digest() {
    if command -v sha256sum >/dev/null 2>&1; then
        packet_sum=$(sha256sum <"$1")
    else
        packet_sum=$(shasum -a 256 <"$1")
    fi
    printf '%s\n' "${packet_sum%% *}"
}

# packet_unpack ZIP SHA256 FOLDER: authenticate one archive before reading
# its directory. Print the path of its only top folder.
packet_unpack() {
    [ -f "$1" ] && [ -n "$2" ] && [ "$(packet_digest "$1")" = "$2" ] || packet_die 'wrong parent archive'
    mkdir -p "$3"
    packet_new=$(mktemp -d "$work/unpack.XXXXXXXX") || exit 1
    unzip -q "$1" -d "$packet_new" >&2 </dev/null || exit 1
    packet_top=$(ls -A "$packet_new")
    [ -d "$packet_new/$packet_top" ] && [ "$(ls -A "$packet_new" | wc -l | tr -d ' ')" = 1 ] ||
        packet_die 'wrong root directory'
    [ ! -e "$3/$packet_top" ] || packet_die 'wrong root directory'
    mv "$packet_new/$packet_top" "$3/" || exit 1
    rmdir "$packet_new"
    printf '%s\n' "$3/$packet_top"
}

# packet_tool PATH ARGUMENTS: run one check of this checkout and print its
# name and last line. Leave the extension out to run X.sh, or X.py while no
# shell driver exists. A packet cannot select a program: the folder must be
# one of the three audit folders. On failure print the end of both streams.
# Set packet_keep to a file name to keep the complete output of the check.
packet_tool() {
    packet_path=$1
    shift
    case ${packet_path%/*} in
        "$here"|"$s1"|"$proofs") ;;
        *) packet_die 'expected a local audit' ;;
    esac
    case $packet_path in
        *.sh|*.py) ;;
        *) if [ -f "$packet_path.sh" ]; then packet_path=$packet_path.sh; else packet_path=$packet_path.py; fi ;;
    esac
    [ -f "$packet_path" ] || packet_die 'expected a local audit'
    packet_name=${packet_path##*/}
    packet_log=$(mktemp -d "$work/tool.XXXXXXXX")
    packet_code=0
    case $packet_path in
        *.py) "${PYTHON:-python3.12}" -OBS "$packet_path" "$@" ;;
        *)
            read -r packet_line <"$packet_path" || :
            case $packet_line in
                '#!/bin/sh'*) sh "$packet_path" "$@" ;;
                *) bash "$packet_path" "$@" ;;
            esac ;;
    esac >"$packet_log/out" 2>"$packet_log/err" </dev/null || packet_code=$?
    # An older check can end with status 0 after an error of the shell itself.
    if [ "$packet_code" = 0 ]; then
        packet_shell=0
        grep -Eq "$packet_broken" "$packet_log/err" || packet_shell=$?
        [ "$packet_shell" = 1 ] || packet_code=1
    fi
    if [ "$packet_code" != 0 ]; then
        printf '%s\n' "$packet_name" >&2
        tail -c 900 "$packet_log/out" >&2
        tail -c 1800 "$packet_log/err" >&2
        exit 1
    fi
    if [ "$packet_name" = loan_counter.sh ]; then
        packet_last=$(jq -r -L "$here" 'include "shown"; .interpreter // error("missing summary") | shown' \
            "$packet_log/out") || packet_die "$packet_name printed no summary"
    else
        packet_last=$(awk 'NF { line = $0; n++ }
            END { if (!n) exit 1; sub(/[ \t\r\f\v]+$/, "", line)
                  if (n == 1) sub(/^[ \t\r\f\v]+/, "", line); print line }' "$packet_log/out") ||
            packet_die "$packet_name printed nothing"
    fi
    printf '%s %s\n' "$packet_name" "$packet_last"
    [ -z "${packet_keep:-}" ] || cp "$packet_log/out" "$packet_keep"
    rm -r "$packet_log"
}

# packet_jobs PLAN JOBS COMMAND: PLAN is an array of phases. A phase is an
# array of groups and a group an array of argument lists. Run the phases in
# order, up to JOBS groups at a time, and the lists of a group in order.
# COMMAND is a function of this shell. It receives one argument list.
packet_jobs() {
    packet_plan=$1
    packet_max=$2
    packet_call=$3
    packet_phase=0
    packet_phases=$(json_number length "$packet_plan") || packet_die 'missing schedule'
    packet_state=$(mktemp -d "$work/jobs.XXXXXXXX")
    while [ "$packet_phase" -lt "$packet_phases" ]; do
        packet_groups=$(json_number --argjson p "$packet_phase" '.[$p] | length' "$packet_plan") ||
            packet_die 'missing schedule'
        packet_pids=
        packet_job=0
        while [ "$packet_job" -lt "$packet_max" ] && [ "$packet_job" -lt "$packet_groups" ]; do
            packet_worker &
            packet_pids="$packet_pids $!"
            packet_job=$((packet_job + 1))
        done
        packet_code=0
        for packet_pid in $packet_pids; do wait "$packet_pid" || packet_code=1; done
        [ "$packet_code" = 0 ] || exit 1
        packet_phase=$((packet_phase + 1))
    done
    rm -r "$packet_state"
}

# A worker takes the next group that nobody has taken. It is a subshell, so
# a refusal ends this worker, and the others stop at their next group.
packet_worker() {
    trap ': >"$packet_state/failed"; exit 1' EXIT
    packet_group=0
    while [ "$packet_group" -lt "$packet_groups" ]; do
        [ ! -e "$packet_state/failed" ] || exit 1
        if mkdir "$packet_state/$packet_phase.$packet_group" 2>/dev/null; then
            packet_step=0
            packet_steps=$(json_number --argjson p "$packet_phase" --argjson g "$packet_group" \
                '.[$p][$g] | length' "$packet_plan") || exit 1
            while [ "$packet_step" -lt "$packet_steps" ]; do
                packet_list=$(jq -r --argjson p "$packet_phase" --argjson g "$packet_group" \
                    --argjson s "$packet_step" '.[$p][$g][$s] | @sh' "$packet_plan") || exit 1
                eval "set -- $packet_list"
                "$packet_call" "$@"
                packet_step=$((packet_step + 1))
            done
        fi
        packet_group=$((packet_group + 1))
    done
    trap - EXIT
}
