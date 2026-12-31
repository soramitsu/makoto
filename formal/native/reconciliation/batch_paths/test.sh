#!/usr/bin/env bash
# Compare the path graphs, the control table and the refusals with those
# of the retired engine. Then check how the host treats solver answers.
set -euo pipefail
# This script uses <( ), which bash 3.2 refuses in POSIX mode. So errexit
# is off inside $( ), and every step of such a function returns its failure.
here=$(cd "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
# Bash 3.2 leaves an EXIT trap with status 0 after a failed ${name:?}.
# Only a run that reaches its end may report success.
finished=
trap 'status=$?; rm -rf "$dir"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'echo "stopped by a signal" >&2; exit 143' HUP INT TERM
build() {
    sh "$here/../../toolchain.sh" --ordinary \
        "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$here/../$1" "$dir/$1" >&2 || return 1
    echo "$dir/$1"
}
BATCH_PATHS=${BATCH_PATHS:-$(build batch_paths)}
SYMBOLIC_CIRCUIT=${SYMBOLIC_CIRCUIT:-$(build symbolic_circuit)}
ADAPTIVE_CHECKS=${ADAPTIVE_CHECKS:-$(build adaptive_checks)}
export BATCH_PATHS SYMBOLIC_CIRCUIT ADAPTIVE_CHECKS
host=$here/../batch_paths.sh
cases=$here/fixtures/cases.json
digest() {
    if command -v sha256sum >/dev/null; then sha256sum | cut -c1-64
    else shasum -a 256 | cut -c1-64
    fi
}
same() {
    # Two failed commands would both give an empty text or null.
    if [[ ! $1 || $1 == null || $1 != "$2" ]]; then echo "$3: expected $1, got $2" >&2; exit 1; fi
}
refuse() {
    local reason=$1 status=0
    shift
    "$@" >"$dir/out" 2>"$dir/error" || status=$?
    [[ $status == 1 && ! -s $dir/out ]] || { echo "status $status for $reason" >&2; exit 1; }
    same "$reason" "$(cat "$dir/error")" refusal
}

for name in adaptive valid payment; do
    gzip -dc "$here/fixtures/$name.bin.gz" >"$dir/$name"
    same "$(jq -r ".bodies.$name.sha256" "$cases")" "$(digest <"$dir/$name")" "$name body"
    # One count reaches the threshold on every path. Its line has no graph.
    "$BATCH_PATHS" formulas "$dir/$name" >"$dir/graphs"
    same 'selector 0' "$(grep '^selector ' "$dir/graphs" | sort -u)" "$name count"
    same "$(jq -r ".bodies.$name.graphs" "$cases")" "$(grep -v '^selector ' "$dir/graphs" | digest)" "$name graphs"
    same "$(jq -r ".bodies.$name.edits" "$cases")" "$("$BATCH_PATHS" edits "$dir/$name" | digest)" "$name controls"
done
same "$(jq -r .row "$cases")" "$("$BATCH_PATHS" row | digest)" 'row model'
cmp "$here/../symbolic_circuit/trace.json" <("$BATCH_PATHS" operators; echo)

# A changed word gives the graphs or the refusal that the case records.
# Like the host, check each count before the graphs that assume it.
summed() {
    local line
    : >"$dir/error"
    while read -r line; do
        "$BATCH_PATHS" circuit "$dir/changed" all "${line#selector }" >"$dir/count" || return 1
        "$SYMBOLIC_CIRCUIT" selector base "$dir/count" >/dev/null 2>"$dir/error" || return 1
    done < <(grep '^selector ' "$dir/graphs" | sort -u)
}
count=0
while IFS=$'\t' read -r name pc word graphs refusal; do
    "$BATCH_PATHS" replace "$dir/$name" "$pc" "$word" >"$dir/changed"
    if cmp -s "$dir/$name" "$dir/changed"; then echo "case $count has no change" >&2; exit 1; fi
    "$BATCH_PATHS" formulas "$dir/changed" >"$dir/graphs"
    if ! summed; then same "$refusal" "$(cat "$dir/error")" "case $count"
    elif [[ $graphs == - ]]; then same "refused $refusal" "$(tail -n 1 "$dir/graphs")" "case $count"
    else same "$graphs" "$(grep -v '^selector ' "$dir/graphs" | digest)" "case $count"
    fi
    count=$((count+1))
done < <(jq -r '.changes[]|[.body,.pc,.word,.graphs//"-",.refusal//"-"]|@tsv' "$cases")
same "$(jq '.changes|length' "$cases")" "$count" cases

# The selector of the payment body, first alone and then with changes of
# its gate, a comparison and its threshold.
jq -c '[.sample.layout,.sample.edits]' "$cases" >"$dir/layout"
bash "$host" --sample-graph "$dir/payment" "$dir/layout" --mutations >"$dir/sample"
same "$(jq -r .sample.graph "$cases")" "$(jq -cj '.[0]' "$dir/sample" | digest)" selector
same "$(jq -c .sample.refusals "$cases")" "$(jq -c '.[1]' "$dir/sample")" 'selector refusals'
# A request has a layout of four places and edits of three fields.
for change in '.+[0]' '.[0]|=.+[0]' '.[0]|=.[:3]' '.[1][0]|=.+[0]' '.[1][0]|=.[:2]'; do
    jq -c "$change" "$dir/layout" >"$dir/request"
    status=0
    bash "$host" --sample-graph "$dir/payment" "$dir/request" --mutations >"$dir/out" 2>"$dir/error" || status=$?
    [[ $status == 1 && ! -s $dir/out && -s $dir/error ]] || { echo "request $change has status $status" >&2; exit 1; }
done
same '{"gate_assignments":64,"word_pairs":256,"word_outputs":20,"selector_changes":4,"wsp_masks":31}' \
    "$(bash "$host" --circuit-controls)" 'circuit controls'

# The row archive has its own host. A stand-in records the arguments that
# it receives and ends with a chosen status.
rows=$dir/row-host
mkdir "$rows"
cp "$host" "$here/../reservation_host.sh" "$rows/"
cat >"$rows/adaptive_rows.sh" <<'S'
#!/bin/sh
printf '%s\n' "$@" >"$ROWS_SEEN"
if [ "$ROWS_STATUS" != 0 ]; then echo 'row archive refused' >&2; exit "$ROWS_STATUS"; fi
echo 'row archive report'
S
machine() {
    ROWS_SEEN=$dir/seen ROWS_STATUS=$1 bash "$rows/batch_paths.sh" --machine "$dir/a machine" "${@:2}"
}
for variant in default residual; do
    for mode in replay produce; do
        for changes in '' --mutations; do
            printf '%s\n' "$dir/a machine" --certify "$variant" "--$mode" "$dir/a proof" >"$dir/wanted"
            set -- "--$mode" "$dir/a proof"
            if [[ $variant != default ]]; then set -- "--$variant" "$@"; fi
            if [[ $mode == produce ]]; then
                set -- "$@" --cadical "$dir/a solver"
                printf '%s\n' --cadical "$dir/a solver" >>"$dir/wanted"
            fi
            if [[ $changes ]]; then
                set -- "$@" "$changes"
                echo "$changes" >>"$dir/wanted"
            fi
            rm -f "$dir/seen"
            machine 0 "$@" >"$dir/out" 2>"$dir/error" ||
                { echo "row archive $variant $mode ended with status $?" >&2; exit 1; }
            cmp "$dir/wanted" "$dir/seen"
            same 'row archive report' "$(cat "$dir/out")" "row archive $variant $mode"
            [[ ! -s $dir/error ]]
            rm "$dir/seen"
            refuse 'row archive refused' machine 1 "$@"
            cmp "$dir/wanted" "$dir/seen"
        done
    done
done
for code in 2 7; do
    status=0
    machine "$code" --replay "$dir/a proof" >"$dir/out" 2>"$dir/error" || status=$?
    [[ $status == "$code" && ! -s $dir/out ]] || { echo "row archive status $status for $code" >&2; exit 1; }
done

# The certificate of a path holds for any sampled count, so the evidence
# cannot show a wrong selector. This private host pins the edited body too.
# Stand-ins accept every certificate, and only the count can refuse it.
linked=$dir/linked-host
mkdir "$linked" "$linked/timed_closure"
"$BATCH_PATHS" edit "$dir/payment" 174 65536 >"$dir/pair"
printf '{"bodies":{"payment":"%s","pair":"%s"}}' "$(digest <"$dir/payment")" "$(digest <"$dir/pair")" \
    >"$linked/timed_closure/caller-links.json"
pin=$(digest <"$linked/timed_closure/caller-links.json")
former=$(digest <"$here/../timed_closure/caller-links.json")
sed "s/$former/$pin/" "$host" >"$linked/batch_paths.sh"
[[ $(grep -c "$pin" "$linked/batch_paths.sh") == 1 ]]
cp "$here/../reservation_host.sh" "$linked/"
printf '#!/bin/sh\ncat "$2"\n' >"$linked/batch_image.sh"
printf '#!/bin/sh\necho %s\n' "'[\"cnf\",\"lrat\"]'" >"$linked/path_evidence.sh"
cat >"$dir/forms" <<'S'
#!/bin/sh
case $1 in
    path) cat "$2" ;;
    expression)
        case $(cat "$2") in
            '"before"') printf 'p cnf 1 2\n1 0\n-1 0\n' ;;
            '"after"') printf 'p cnf 1 2\n1 0\n1 0\n' ;;
            *) echo row ;;
        esac ;;
    *) echo '{"certificates":[]}' ;;
esac
S
# The reader itself, with a chosen fault.
cat >"$dir/reader" <<'S'
#!/bin/sh
if [ "$1" = report ] && [ "$FAULT" = report ]; then "$READER" "$@" | sed 's/"unsat":90/"unsat":91/'; exit; fi
"$READER" "$@" || exit 1
if [ "$1" = formulas ]; then
    echo formulas >>"$CALLS"
    if [ "$(($(wc -l <"$CALLS")))" = "$FAULT" ]; then echo; fi
fi
S
chmod +x "$dir/forms" "$dir/reader"
linked() {
    local fault=$1 body=$2
    shift 2
    rm -f "$dir/calls"
    READER=$BATCH_PATHS CALLS=$dir/calls FAULT=$fault BATCH_PATHS=$dir/reader PATH_FORMULAS=$dir/forms \
        PATH_CONTROLS=true MAKOTO_RUP_CHECK=true PATH_ENTER=true MAKOTO_STREAM_RUP=true \
        bash "$linked/batch_paths.sh" --image "$body" --replay "$dir/evidence" "$@"
}
linked none "$dir/payment" >"$dir/out"
same '{"certificates":[]}' "$(jq -c . "$dir/out")" 'linked body'
same 1 "$(($(wc -l <"$dir/calls")))" 'formula extractions'
refuse 'different vector count' linked none "$dir/pair"
# The controls extract the formulas five more times.
linked none "$dir/payment" --mutations >"$dir/out"
same '{"certificates":[],"rejected":["cnf","lrat"]}' "$(jq -c . "$dir/out")" 'linked controls'
same 6 "$(($(wc -l <"$dir/calls")))" 'formula extractions'
for n in 2 6; do refuse 'different regenerated formula' linked "$n" "$dir/payment" --mutations; done

# A solver that repeats a fixed verdict for one question.
cat >"$dir/solver" <<'S'
#!/bin/sh
if [ "$1" = -version ]; then echo 'Z3 version 5.5.0 - 64 bit'; exit; fi
awk -v answer="$ANSWER" '
    /^\(echo "/ {
        sub(/^\(echo "/,""); sub(/"\)$/,"")
        if (answer=="short" && /^done/) exit
        if (answer=="fewer" && /^done/) $0="done 89"
        print; next
    }
    $0=="(check-sat)" {
        n++
        if (n==3 && answer!="short" && answer!="fewer") print answer
        else print "unsat"
        next
    }
    /reason-unknown/ {
        if (n==3 && answer=="unknown") print "(:reason-unknown \"timeout\")"
        else print "(:reason-unknown \"\")"
    }' "$1"
S
chmod +x "$dir/solver"
prove() { ANSWER=$1 Z3=$dir/solver bash "$host" --observations "$dir/payment"; }
prove unsat >"$dir/report"
same "$(jq -c .report "$cases")" "$(jq -c .batch "$dir/report")" report
same 90 "$(jq .batch.unsat "$dir/report")" queries
recount() { READER=$BATCH_PATHS FAULT=report BATCH_PATHS=$dir/reader prove unsat; }
refuse 'different query count' recount
refuse "$(jq -r .texts.sat "$cases")" prove sat
refuse "$(jq -r .texts.unknown "$cases")" prove unknown
refuse 'unexpected solver answer: (error "line 9")' prove '(error "line 9")'
refuse 'incomplete solver answers' prove short
refuse 'incomplete solver answers' prove fewer
head -c 3952 "$dir/payment" >"$dir/short"
refuse 'unexpected batch size' bash "$host" --observations "$dir/short"
refuse 'invalid solver timeout' bash "$host" --observations "$dir/payment" --timeout 0

# A host that is stopped has not refused anything.
printf '#!/bin/sh\nkill -s TERM "$PPID"\n' >"$dir/stop"
chmod +x "$dir/stop"
for shell in sh bash; do
    status=0
    BATCH_PATHS=$dir/stop "$shell" "$host" --circuit-controls >"$dir/out" 2>"$dir/error" || status=$?
    [[ $status == 143 && ! -s $dir/out ]] || { echo "status $status for a stopped host" >&2; exit 1; }
    same 'stopped by a signal' "$(cat "$dir/error")" 'stopped host'
done

# No call of a reader, a host or the solver may pass without an answer.
. "$here/silent.sh"
printf '#!/bin/sh\necho %s\n' "'"'{"controls":[["edit","before","after"]],"expression":"row","statements":3}'"'" >"$dir/model"
chmod +x "$dir/model"
(
    for name in BATCH_PATHS SYMBOLIC_CIRCUIT ADAPTIVE_CHECKS; do quiet "$name" "${!name}"; done
    quiet Z3 "$dir/solver"
    quiet PATH_FORMULAS "$dir/forms"
    quiet ADAPTIVE_ROWS "$dir/model"
    for name in BATCH_PATHS SYMBOLIC_CIRCUIT ADAPTIVE_CHECKS Z3 PATH_FORMULAS ADAPTIVE_ROWS; do
        export "$name=$dir/quiet/$name"
    done
    # The two certificate readers and the inventory answer by status only.
    export ANSWER=unsat PATH_CONTROLS=true MAKOTO_RUP_CHECK=true PATH_ENTER=true MAKOTO_STREAM_RUP=true
    for name in batch_image path_evidence; do
        mv "$linked/$name.sh" "$dir/$name"
        chmod +x "$dir/$name"
        quiet "$name" "$dir/$name"
        cp "$dir/quiet/$name" "$linked/$name.sh"
    done
    printf '#!/bin/sh\necho rows\n' >"$dir/row-report"
    chmod +x "$dir/row-report"
    quiet adaptive_rows "$dir/row-report"
    cp "$dir/quiet/adaptive_rows" "$rows/adaptive_rows.sh"
    jq -c '.[1]|=.[:1]' "$dir/layout" >"$dir/request"
    silent 'sh bash' . "$host" --observations "$dir/payment"
    silent 'sh bash' . "$host" --sample-graph "$dir/payment" "$dir/request" --mutations
    # A reader that ends by its time limit has not refused the edit.
    export ENDING=ALRM
    silent 'sh bash' . "$host" --sample-graph "$dir/payment" "$dir/request" --mutations
    for shell in sh bash; do
        calls "$shell" 'BATCH_PATHS sample-circuit 2' "$host" --sample-graph "$dir/payment" "$dir/request" --mutations
        grep -q '^a reader ended with status 142 and no refusal$' "$dir/reason" ||
            { echo "$shell does not name the stopped reader:" >&2; cat "$dir/reason" >&2; exit 1; }
    done
    unset ENDING
    silent 'sh bash' ' 1$' "$host" --circuit-controls
    silent 'sh bash' '( 1|path_evidence .* 2)$' "$linked/batch_paths.sh" --image "$dir/payment" --replay "$dir/evidence" --mutations
    silent 'sh bash' . "$linked/batch_paths.sh" --row-formula adaptive "$dir/payment" "$dir/evidence" --mutations
    silent 'sh bash' . "$rows/batch_paths.sh" --machine "$dir/a machine" --replay "$dir/a proof"
)
echo "$(silenced) silent calls refused"

if command -v "${Z3:-z3}" >/dev/null; then
    bash "$host" --observations "$dir/payment" --mutations >"$dir/proof"
    same "$(jq -cS '.report|del(.solver)' "$cases")" "$(jq -cS '.batch|del(.solver)' "$dir/proof")" proof
    same "$(jq -cS .controls "$cases")" "$(jq -cS .controls "$dir/proof")" 'instruction controls'
    echo "batch paths passed with Z3 ($count changed bodies)"
else
    echo "batch paths passed without Z3 ($count changed bodies)"
fi
finished=yes
