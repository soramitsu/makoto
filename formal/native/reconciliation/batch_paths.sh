#!/usr/bin/env bash
# Prove the entry and the three inductive cuts of the linked ARM64 batch.
# The symbolic machine, the row model and the queries come from the
# batch_paths package. Z3 decides them, and path_evidence.sh replays the
# LRAT proofs. The caller must also check the source, the linked identity
# and the ABI.
set -euo pipefail
# Outside POSIX mode bash clears errexit inside a command substitution.
[ -z "${BASH_VERSION:-}" ] || set -o posix
# shellcheck source=reservation_host.sh
source "$(dirname "$0")/reservation_host.sh"
usage() {
    cat <<'TEXT'
usage: batch_paths.sh --circuit-controls
       batch_paths.sh --row-formula NAME FUNCTIONS DIR [--cadical FILE] [--mutations]
       batch_paths.sh --sample-graph BODY LAYOUT [--mutations]
       batch_paths.sh --observations BODY [--timeout SECONDS] [--mutations] [--lrat DIR]
       batch_paths.sh (--image FILE | --machine DIR [--payment-first | --residual |
                      --leading | --collected]) (--replay DIR | --produce DIR
                      --cadical FILE) [--mutations]
Set MAKOTO_DRIVER to the self-hosted package driver, or BATCH_PATHS,
SYMBOLIC_CIRCUIT and ADAPTIVE_CHECKS to built readers. KAMOTSU builds
path_formulas and adaptive_rows unless PATH_FORMULAS and ADAPTIVE_ROWS
name them. Z3 and PATH_CONTROLS select those programs.
TEXT
}
invalid() {
    usage >&2
    if [[ ${1:-} ]]; then echo "batch_paths.sh: error: $1" >&2; fi
    exit 2
}
# In POSIX mode echo expands backslashes, so data goes through printf.
say() { printf '%s\n' "$1" >&2; }
die() { say "$1"; exit 1; }
case ${1:-} in -h|--help) usage; exit 0 ;; esac
command=image
case ${1:-} in
    --circuit-controls|--row-formula|--sample-graph|--observations) command=${1#--}; shift ;;
esac
positional=()
image='' machine='' variant='' evidence='' create='' solver='' lrat='' seconds=60 changes=''
while (( $# )); do
    case $1 in
        --mutations) changes=yes; shift; continue ;;
        --payment-first|--residual|--leading|--collected)
            [[ $command == image && ! $variant ]] || invalid
            variant=${1#--}; shift; continue ;;
        --*=*) set -- "${1%%=*}" "${1#*=}" "${@:2}" ;;
        --*) ;;
        *) positional+=("$1"); shift; continue ;;
    esac
    (( $# > 1 )) && [[ $2 && $2 != --* ]] || invalid
    case $command:$1 in
        image:--image) [[ ! $image$machine ]] || invalid; image=$2 ;;
        image:--machine) [[ ! $image$machine ]] || invalid; machine=$2 ;;
        image:--produce|image:--replay)
            [[ ! $evidence ]] || invalid
            evidence=$2
            if [[ $1 == --produce ]]; then create=yes; fi ;;
        image:--cadical|row-formula:--cadical) solver=$2 ;;
        observations:--timeout) seconds=$2 ;;
        observations:--lrat) lrat=$2 ;;
        *) invalid ;;
    esac
    shift 2
done
wanted=0
case $command in
    circuit-controls) [[ ! $changes ]] || invalid ;;
    row-formula) wanted=3 ;;
    sample-graph) wanted=2 ;;
    observations) wanted=1; [[ $seconds =~ ^-?[0-9]+$ ]] || invalid ;;
    image)
        [[ $image$machine && $evidence ]] || invalid
        if [[ $create ]]; then [[ $solver ]] || invalid '--cadical and --produce must be used together'
        else [[ ! $solver ]] || invalid '--cadical and --produce must be used together'
        fi
        [[ $machine || ! $variant ]] || invalid 'a row variant requires --machine' ;;
esac
(( ${#positional[@]} == wanted )) || invalid

reservation_init
# Bash 3.2 leaves an EXIT trap with status 0 after a failed ${name:?}.
# Only a run that reaches its end may report success.
finished=
trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
# A row archive has its own host, which calls --row-formula for each row.
if [[ $machine ]]; then
    set -- "$machine" --certify "${variant:-default}"
    if [[ $create ]]; then set -- "$@" --produce "$evidence" --cadical "$solver"
    else set -- "$@" --replay "$evidence"
    fi
    if [[ $changes ]]; then set -- "$@" --mutations; fi
    # A failure ends the run here and keeps its status.
    reply bash "$here/adaptive_rows.sh" "$@"
    finished=yes
    exit 0
fi

# Build a program once with the self-hosted driver.
native() {
    if [[ ! ${!1:-} ]]; then
        sh "$here/../toolchain.sh" --ordinary \
            "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$here/$2" "$work/${2##*/}" >&2 || return 1
        printf -v "$1" '%s' "$work/${2##*/}"
    fi
    export "${1?}"
}
reader() {
    local built
    if [[ ! ${!1:-} ]]; then
        built=$(build_reader "$2") || return 1
        printf -v "$1" '%s' "$built"
    fi
    export "${1?}"
}
native BATCH_PATHS batch_paths
paths=$BATCH_PATHS
z3=${Z3:-z3}

# Run a reader. Only status 1 with a text is a refusal. A reader that says
# nothing, is missing or ends by a signal or a time limit leaves a mark.
ask() {
    local status=0
    "$@" >"$work/answer" 2>"$work/reason" || status=$?
    if [[ $status != 0 || ! -s $work/answer ]]; then
        if [[ $status != 1 || ! -s $work/reason ]]; then
            echo "a reader ended with status $status and no refusal" >"$work/broken"
        fi
        if [[ -s $work/reason ]]; then cat "$work/reason" >&2; else echo 'invalid Core inputs' >&2; fi
        return 1
    fi
    cat "$work/answer"
}
# A control expects a refusal. A broken reader has not refused anything.
spoken() { [[ ! -e $work/broken ]] || die "$(cat "$work/broken")"; }
digest() {
    if command -v sha256sum >/dev/null; then sha256sum <"$1" | cut -c1-64
    else shasum -a 256 <"$1" | cut -c1-64
    fi
}
circuit() { native SYMBOLIC_CIRCUIT symbolic_circuit || return 1; ask "$SYMBOLIC_CIRCUIT" "$1" base "$2"; }
# The answer to a complete sum of the 256 comparisons is null.
whole() {
    circuit selector "$work/count" >"$work/sum" || return 1
    [[ $(cat "$work/sum") == null ]] ||
        { echo 'invalid answer to a complete sum' >"$work/broken"; say 'invalid Core inputs'; return 1; }
}
# Check that one count of the paths is that sum.
counted() {
    ask "$paths" circuit "$1" "$2" "$3" >"$work/count" || return 1
    whole
}
certificate() {
    if reply sh "$here/path_evidence.sh" --timeout 120 --problem "$1" "${@:2}" 2>"$work/unproved"; then return; fi
    if [[ -s $work/unproved ]]; then cat "$work/unproved" >&2; else echo 'proof replay failed' >&2; fi
    return 1
}

# Read the answers of Z3 in the order of the paths and stop at the first
# failure. The status is 3 for a counterexample, 4 for an open query and
# 1 for a refusal. An error or a missing line cannot pass as a proof.
answers() {
    local body=$1 only=$2 line verdict why n=0 checked=' '
    while IFS= read -r line; do
        case $line in
            'selector '*)
                line=${line#selector }
                if [[ $checked != *" $line "* ]]; then
                    counted "$body" "$only" "$line" || return 1
                    checked="$checked$line "
                fi ;;
            'query '*)
                IFS= read -r verdict && IFS= read -r why || break
                case $verdict in
                    unsat) n=$((n+1)) ;;
                    sat) say "unproved ${line#query }"; return 3 ;;
                    unknown)
                        why=${why#(:reason-unknown \"}
                        say "inconclusive ${line#query }: ${why%\"*}"
                        return 4 ;;
                    *) say "unexpected solver answer: $verdict"; return 1 ;;
                esac ;;
            'refused '*) say "${line#refused }"; return 1 ;;
            'done '*)
                [[ $line == "done $n" && $n -gt 0 ]] || break
                echo "$n"
                return 0 ;;
            *) say "unexpected solver answer: $line"; return 1 ;;
        esac
    done
    echo 'incomplete solver answers' >&2
    return 1
}
prove() {
    local body=$1 only=$2 status=0 engine
    ask "$paths" script "$body" "$only" "$timeout" >"$work/queries" || return 1
    rm -f "$work/pipe" || return 1
    mkfifo "$work/pipe" || return 1
    "$z3" "$work/queries" >"$work/pipe" 2>&1 &
    engine=$!
    answers "$body" "$only" <"$work/pipe" || status=$?
    kill "$engine" 2>/dev/null || true
    wait "$engine" 2>/dev/null || true
    return "$status"
}

# Alter the words after extraction. A hash failure cannot pass these tests.
instruction_controls() {
    local body=$1 kind start pc mask label reason status refuted='' malformed=''
    ask "$paths" edits "$body" >"$work/edits" || return 1
    while IFS=$'\t' read -r kind start pc mask label reason <&3; do
        ask "$paths" edit "$body" "$pc" "$mask" >"$work/changed" || return 1
        status=0
        prove "$work/changed" "$start" >"$work/accepted" 2>"$work/refused" || status=$?
        spoken || return 1
        case $kind:$status in
            counterexample:0) say "accepted changed instruction: $label"; return 1 ;;
            structural:0) say "accepted malformed instruction: $label"; return 1 ;;
            counterexample:3) refuted="$refuted,\"$label\":$pc" ;;
            structural:1|structural:3)
                if ! grep -Fq -- "$reason" "$work/refused"; then
                    say "unexpected failure for $label: $(cat "$work/refused")"
                    return 1
                fi
                malformed="$malformed,\"$label\":$pc" ;;
            *) cat "$work/refused" >&2; return 1 ;;
        esac
    done 3<"$work/edits"
    printf '{"counterexamples":{%s},"structural":{%s}}' "${refuted#,}" "${malformed#,}"
}

# Build the tools of path_evidence.sh once for all paths.
certificate_readers() {
    reader PATH_FORMULAS path_formulas
    native PATH_CONTROLS path_controls
    native MAKOTO_RUP_CHECK ../rup_check
    if [[ ! ${PATH_ENTER:-} ]]; then
        "${CC:-cc}" -std=c11 -O2 -Wall -Wextra -Werror "$here/path_controls/enter.c" -o "$work/enter"
        export PATH_ENTER=$work/enter
    fi
    if [[ ! ${MAKOTO_STREAM_RUP:-} ]]; then
        "${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -Werror "$here/../rup.cpp" -o "$work/rup"
        export MAKOTO_STREAM_RUP=$work/rup
    fi
}
# The controls need the same formula from five more extractions.
regenerated() {
    local n
    for n in 1 2 3 4 5; do
        ask "$paths" formulas "$1" >"$work/paths/again" || return 1
        cmp -s "$work/formulas" "$work/paths/again" || { say 'different regenerated formula'; return 1; }
        ask "$PATH_FORMULAS" path "$work/paths/graph" >"$work/paths/again.cnf" || return 1
        cmp -s "$work/paths/problem.cnf" "$work/paths/again.cnf" ||
            { say 'different regenerated formula'; return 1; }
    done
}
# Replay or produce the certificate of every path without splitting it.
# The formulas hold for any count, so its sum has a check of its own.
lrat_audit() {
    local body=$1 folder=$2 start number end graph name records='' rejected='' item seen names=() checked=' '
    mkdir -p "$work/paths" || return 1
    ask "$paths" formulas "$body" >"$work/formulas" || return 1
    while read -r start number end graph <&3; do
        if [[ $start == refused ]]; then
            printf '%s\n' "$number $end $graph" | sed 's/ *$//' >&2
            return 1
        fi
        if [[ $start == selector ]]; then
            if [[ $checked != *" $number "* ]]; then
                counted "$body" all "$number" || return 1
                checked="$checked$number "
            fi
            continue
        fi
        printf '%s' "$graph" >"$work/paths/graph" || return 1
        name=$start-$number-$end
        if [[ $end == -1 ]]; then name=$start-$number-return; fi
        ask "$PATH_FORMULAS" path "$work/paths/graph" >"$work/paths/problem.cnf" || return 1
        if [[ $solver ]]; then
            certificate "$work/paths/problem.cnf" --produce "$folder/$name" --cadical "$solver" >"$work/paths/receipt" || return 1
        else
            certificate "$work/paths/problem.cnf" --replay "$folder/$name" >"$work/paths/receipt" || return 1
        fi
        item=$(cat "$work/paths/receipt") || return 1
        records="$records,[$start,$number,$end,${item#[}"
        names+=("$name")
        if [[ $changes && $start == 0 && $number == 0 ]]; then
            regenerated "$body" || return 1
            certificate "$work/paths/problem.cnf" --replay "$folder/$name" --mutations >"$work/paths/rejected" || return 1
            rejected=$(cat "$work/paths/rejected") || return 1
        fi
    done 3<"$work/formulas"
    # The status of a substitution in an argument would be lost.
    seen=$(ask "$paths" reached "$body") || return 1
    printf '[%s,[%s]]' "$seen" "${records#,}" >"$work/paths/records" || return 1
    ask "$PATH_FORMULAS" inventory "$body" "$work/paths/records" >"$work/paths/report" || return 1
    "$PATH_CONTROLS" inventory "$folder" "${names[@]}" >/dev/null 2>&1 || { echo 'unexpected proof data' >&2; return 1; }
    item=$(cat "$work/paths/report") || return 1
    if [[ $changes ]]; then item="${item%\}},\"rejected\":$rejected}"; fi
    printf '%s' "$item"
}

circuit_controls() {
    local kind data result sep=''
    native ADAPTIVE_CHECKS adaptive_checks
    # A failed build inside a control would look like a refusal.
    native SYMBOLIC_CIRCUIT symbolic_circuit
    ask "$ADAPTIVE_CHECKS" requests >"$work/requests"
    ask "$paths" observe "$work/requests" >"$work/observations"
    printf '[' >"$work/observed"
    while read -r kind data <&3; do
        if [[ $kind != '=' ]]; then
            printf '%s' "$data" >"$work/graph"
            if circuit "$kind" "$work/graph" >"$work/result" 2>"$work/refused"; then
                if [[ $kind == words ]]; then data=$(ask "$paths" field "$work/result" 0)
                else data=$(cat "$work/result")
                fi
            else
                spoken
                data=$(ask "$paths" quote "$work/refused")
            fi
        fi
        printf '%s%s' "$sep" "$data" >>"$work/observed"
        sep=,
    done 3<"$work/observations"
    printf ']' >>"$work/observed"
    ask "$paths" operators >"$work/operators"
    circuit trace "$work/operators" >"$work/trace"
    result=$(ask "$ADAPTIVE_CHECKS" check "$work/observed" "$work/trace")
    printf '%s\n' "$result"
}

# Compare the independent row model with the Core interpreted by Makoto.
row_formula() {
    local name=$1 functions=$2 folder=$3 mode=project n total label receipt sites rejected=''
    certificate_readers
    reader ADAPTIVE_ROWS adaptive_rows
    ask "$paths" row >"$work/reference"
    if [[ $changes ]]; then mode=controls; fi
    ask "$ADAPTIVE_ROWS" "$mode" "$name" "$functions" "$work/reference" >"$work/projection"
    if [[ $changes ]]; then
        # With every symbol bound the gate builder must reduce the whole
        # proposition to a single, fixed literal.
        ask "$paths" field "$work/projection" controls >"$work/controls"
        total=$(number ask "$paths" size "$work/controls")
        for ((n=0;n<total;n++)); do
            ask "$paths" field "$work/controls" "$n" >"$work/control"
            label=$(ask "$paths" field "$work/control" 0)
            ask "$paths" field "$work/control" 1 >"$work/before"
            ask "$paths" field "$work/control" 2 >"$work/after"
            ask "$PATH_FORMULAS" expression "$work/before" >"$work/before.cnf"
            ask "$PATH_FORMULAS" expression "$work/after" >"$work/after.cnf"
            printf 'p cnf 1 2\n1 0\n-1 0\n' | cmp -s - "$work/before.cnf" &&
                printf 'p cnf 1 2\n1 0\n1 0\n' | cmp -s - "$work/after.cnf" || die "control failed: ${label//\"/}"
            rejected="$rejected,$label"
        done
    fi
    ask "$paths" field "$work/projection" expression >"$work/expression"
    ask "$PATH_FORMULAS" expression "$work/expression" >"$work/problem.cnf"
    if [[ $solver ]]; then set -- --produce "$folder" --cadical "$solver"; else set -- --replay "$folder"; fi
    certificate "$work/problem.cnf" "$@" >"$work/receipt"
    receipt=$(cat "$work/receipt")
    sites=$(ask "$paths" field "$work/projection" statements)
    printf '[%s,%s,[%s]]' "$receipt" "$sites" "${rejected#,}" >"$work/row"
    ask "$paths" spaced "$work/row"
}

# Print the count that the linked selector leaves in X8.
sampled() {
    ask "$paths" sample-circuit "$1" "$work/layout" >"$work/count" || return 1
    whole || return 1
    ask "$paths" sample "$1" "$work/layout"
}
sample_graph() {
    local body=$1 n total fields pc word outcomes='' text
    total=$(number ask "$paths" size "$2")
    [[ $total == 2 ]] || die 'invalid sample request'
    ask "$paths" field "$2" 0 >"$work/layout"
    ask "$paths" field "$2" 1 >"$work/edits"
    sampled "$body" >"$work/shared"
    if [[ $changes ]]; then
        total=$(number ask "$paths" size "$work/edits")
        for ((n=0;n<total;n++)); do
            ask "$paths" field "$work/edits" "$n" >"$work/edit"
            fields=$(number ask "$paths" size "$work/edit")
            [[ $fields == 3 ]] || die 'invalid sample request'
            pc=$(ask "$paths" field "$work/edit" 1)
            word=$(ask "$paths" field "$work/edit" 2)
            ask "$paths" replace "$body" "$pc" "$word" >"$work/changed"
            text=null
            if ! sampled "$work/changed" >/dev/null 2>"$work/refused"; then
                spoken
                text=$(ask "$paths" quote "$work/refused")
            fi
            outcomes="$outcomes,$text"
        done
    fi
    text=$(cat "$work/shared")
    printf '[%s,[%s]]' "$text" "${outcomes#,}" >"$work/sample"
    ask "$paths" spaced "$work/sample"
}

observations() {
    local body=$1 version part proved reported
    if [[ $lrat ]]; then certificate_readers; fi
    timeout=0
    if [[ ${#seconds} -lt 9 && $seconds != -* ]]; then timeout=$((10#$seconds*1000)); fi
    prove "$body" all >"$work/proved" || exit 1
    version=$("$z3" -version | awk '{ print $3 }')
    [[ $version =~ ^[0-9]+([.][0-9]+)+$ ]] || die 'invalid solver version'
    part=$(ask "$paths" report "$body" "$version")
    # The report counts the queries again. Z3 must have refuted as many.
    printf '%s' "$part" >"$work/batch"
    proved=$(cat "$work/proved")
    reported=$(number ask "$paths" field "$work/batch" unsat)
    [[ $proved == "$reported" ]] || die 'different query count'
    printf '{"batch":%s' "$part" >"$work/observed"
    if [[ $changes ]]; then
        instruction_controls "$body" >"$work/instruction-controls" || exit 1
        part=$(cat "$work/instruction-controls")
        printf ',"controls":%s' "$part" >>"$work/observed"
    fi
    if [[ $lrat ]]; then
        lrat_audit "$body" "$lrat" >"$work/audit" || exit 1
        part=$(cat "$work/audit")
        printf ',"lrat":%s' "$part" >>"$work/observed"
    fi
    printf '}' >>"$work/observed"
    ask "$paths" spaced "$work/observed"
}

case $command in
    circuit-controls) circuit_controls ;;
    row-formula) row_formula "${positional[@]}" ;;
    sample-graph)
        cat "${positional[0]}" >"$work/body"
        sample_graph "$work/body" "${positional[1]}" ;;
    observations)
        cat "${positional[0]}" >"$work/body"
        observations "$work/body" ;;
    image)
        # The body must be one of the pinned bodies of the caller links.
        pins=$here/timed_closure/caller-links.json
        found=$(digest "$pins")
        [[ $found == 13b81faf4fec2db64c150ccc876f300b9ffdde036918b2ca7847330388659cb7 ]] ||
            die 'changed adaptive caller pins'
        ask "$paths" field "$pins" bodies >"$work/bodies"
        reply bash "$here/batch_image.sh" body "$image" >"$work/body"
        found=$(digest "$work/body")
        [[ ${#found} == 64 ]] && grep -Fq "\"$found\"" "$work/bodies" || die 'wrong body'
        certificate_readers
        if [[ $create ]]; then mkdir "$evidence"; fi
        lrat_audit "$work/body" "$evidence" >"$work/audit" || exit 1
        ask "$paths" indented "$work/audit" ;;
esac
finished=yes
