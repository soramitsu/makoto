#!/bin/sh
# Link unchecked decoder returns to the complete checked LLVM path programs.
#
# --flow checks the control flow certificate with the Lean table reader.
# --pending records the writes of the pending exception. --decode composes the
# decoder theorem of the earlier proofs. Without a mode the return paths are
# joined to both. --reached compiles all 293 modules and compares every
# transcript with the archives.
#
# semantics_flags.sh and semantics_threaded.sh use the last two forms.
# --modules writes the modules below the link. --recheck compiles the
# complete closure in a new folder and compares its transcripts.
#
# The functions options and readers assign variables by name.
# One step of semantics_archive.sh runs in a subshell with its own $work.
# shellcheck disable=SC2154,SC2031
set -eu
# Bash keeps set -e inside $( ) only in this mode.
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() {
    echo 'usage: semantics_link.sh --semantics DIR --integrated DIR'
    echo '           (--archive DIR | --out DIR --packet DIR --arm DIR --lean-bin DIR [--jobs 1..5])'
    echo '       semantics_link.sh --flow --ir DIR (--archive DIR | --out DIR --lean-bin DIR)'
    echo '       semantics_link.sh --pending FLOW --ir DIR (--archive DIR | --out DIR --lean-bin DIR)'
    echo '       semantics_link.sh --decode --packet DIR --arm DIR --integrated DIR'
    echo '           (--archive DIR | --out DIR --lean-bin DIR [--jobs 1..5])'
    echo '       semantics_link.sh --reached --semantics DIR --integrated DIR --packet DIR --arm DIR'
    echo '           (--archive DIR | --out DIR --lean-bin DIR [--jobs 1..5])'
    echo '       semantics_link.sh --modules --semantics DIR --integrated DIR --packet DIR --arm DIR --out DIR'
    echo '       semantics_link.sh --recheck DIR --semantics DIR --integrated DIR --packet DIR --arm DIR'
    echo '           --lean-bin DIR [--jobs 1..10]'
}
# shellcheck source=integrated_host.sh
. "$here/integrated_host.sh"
# shellcheck source=semantics_host.sh
. "$here/semantics_host.sh"
guard
# shellcheck source=semantics_archive.sh
. "$here/semantics_archive.sh"
options '' 'pending semantics integrated packet arm lean-bin ir jobs out archive recheck' \
    'flow decode reached modules' "$@"
lean=$lean_bin
mode=${flow:+flow}${pending:+pending}${decode:+decode}${reached:+reached}${modules:+modules}${recheck:+recheck}
if [ "$mode" = recheck ]; then
    [ -z "$out$archive" ] && [ -n "$lean" ] || misuse '--recheck takes --lean-bin'
    at_most 10
else
    one_of out archive
    at_most 5
fi
given=${semantics:+s}${integrated:+i}${packet:+p}${arm:+a}${ir:+r}
case $mode in
    decode) [ "$given" = ipa ] || misuse '--decode takes --packet, --arm and --integrated' ;;
    pending) [ "$given" = r ] || misuse '--pending FLOW takes --ir and an optional --lean-bin' ;;
    flow) [ "$given" = r ] || misuse '--flow takes --ir and an optional --lean-bin' ;;
    reached|modules|recheck)
        [ "$given" = sipa ] || misuse "--$mode requires --semantics, --integrated, --packet and --arm" ;;
    '')
        case $given in si|si[pa]|sipa) ;; *) misuse 'expected --semantics and --integrated' ;; esac
        case $given${lean:+l}${out:+o} in si|sipalo) ;;
            *) proof_die 'use --packet, --arm and --lean-bin with --out only' ;; esac ;;
    *) misuse 'use one mode' ;;
esac
readers semantics_extract semantics_records semantics_controls gzip_member
theorem=SemanticsReached

run_flow() {
    authentic "$ir/report.json" 1048576 ir "$work/ir.json"
    "$semantics_records" flow "$work/ir.json" >"$work/expected" || exit 1
    proof_archive read "$ir/flow.bin" 33554432 "$(jq -r .flow "$plan")" >"$work/flow.bin" || exit 1
    proof_json "$work/controls.json" /flow/modules >"$work/names.json"
    names=$(jq -r '.[]' "$work/names.json")
    for name in $names; do cp "$here/$name.lean" "$work/data/"; done
    [ ! -e "$work/data/SemanticsCheck.lean" ] || proof_die 'duplicate filename'
    cp "$here/SemanticsCheck.lean" "$work/data/"
    if [ -n "$out" ]; then
        [ -n "$lean" ] || proof_die 'missing --lean-bin'
        lean=$(absolute "$lean")
        first=$(jq -r '.[:2][]' "$work/names.json")
        mkdir "$work/check"
        cp "$work/data"/*.lean "$work/check/"
        (
            # The shell ignores set -e on the left of ||.
            cd "$work/check" || exit 1
            export LEAN_PATH="$work/check" LEAN_NUM_THREADS=1
            for name in $first; do
                "$lean/lean" -j1 -DwarningAsError=true -o "$name.olean" "$name.lean" >/dev/null || exit 1
            done
            "$lean/lean" -j1 -DwarningAsError=true --run SemanticsCheck.lean "$work/flow.bin"
        ) >"$work/accepted" || proof_die 'different flow check'
        cmp -s "$work/accepted" "$work/expected" || proof_die 'different flow check'
    fi
    echo "Flow accepted $(cat "$work/expected")"
    jq -n --slurpfile plan "$plan" --rawfile output "$work/expected" \
        '{parent: $plan[0].reports.ir, table: $plan[0].flow, output: $output}' >"$work/stats.json"
    proof_json "$work/controls.json" /flow/controls >"$work/claims.json"
    program=SemanticsCheck.lean
    imports=$(proof_value "$work/controls.json" /flow/imports)
    sealed flow "$imports" "$work/claims.json" 1
}

run_pending() {
    authentic "$pending/report.json" 1048576 flow
    model_text "$ir" "$work/armv9.ll" 'other model'
    proof_call "$work/inventory" pending_writes inventory "$work/armv9.ll"
    rm "$work/armv9.ll"
    proof_call "$work/mutations" pending_writes controls
    jq -r '.[0].counts | to_entries | map("\u0027\(.key)\u0027: \(.value)") | "{" + join(", ") + "}"' "$work/inventory"
    member "$work/inventory" /0 >"$work/counts.json"
    member "$work/inventory" /1 >"$work/data/writes.json"
    cp "$here/SemanticsPending.lean" "$work/data/"
    jq -n --slurpfile plan "$plan" --slurpfile stats "$work/counts.json" --slurpfile mutations "$work/mutations" \
        '{parent: $plan[0].reports.flow, ir: $plan[0].reports.ir, stats: $stats[0], mutations: $mutations[0]}' \
        >"$work/stats.json"
    proof_json "$here/pending_writes/claims.json" /controls >"$work/claims.json"
    imports=$(proof_value "$here/pending_writes/claims.json" /imports)
    sealed pending "$imports" "$work/claims.json" 1
}

run_decode() {
    decoder_parents
    cp "$work/composed"/*.lean "$work/data/"
    cp "$work/summary.json" "$work/stats.json"
    mkdir "$work/prior"
    cp "$work/base"/*.lean "$work/prior/"
    cp "$work/expected.json" "$work/prior.json"
    proof_json "$here/decoder_cover/claims.json" /controls >"$work/claims.json"
    imports=$(proof_value "$here/decoder_cover/claims.json" /imports)
    sealed decode "$imports" "$work/claims.json" "$jobs"
}

run_link() {
    flow_parents
    flow_paths
    if [ -n "$out" ]; then
        decoder_parents
        same_parents 'base proofs changed'
        mkdir "$work/prior"
        cp "$work/base"/*.lean "$work/prior/"
        cp "$work/parents"/*.lean "$work/prior/"
        [ "$(distinct "$work/prior" "$work/added")" = 290 ] || proof_die 'base proofs changed'
        overlaid "$work/expected.json" "$work/previous.json" >"$work/prior.json"
    fi
    cp "$work/added"/*.lean "$work/data/"
    cp "$work/index.json" "$work/data/"
    jq -n --slurpfile plan "$plan" --slurpfile stats "$work/paths.json" '$plan[0] | {decode: .reports.decode,
        flow: .reports.flow, ir: .reports.ir, table: .flow, stats: $stats[0], modules: 290}' >"$work/stats.json"
    proof_json "$here/flow_paths/claims.json" /controls >"$work/claims.json"
    imports=$(proof_value "$here/flow_paths/claims.json" /imports)
    sealed link "$imports" "$work/claims.json" "$jobs"
}

# compare_reached LOGS.json writes the report on the transcripts of all 293
# modules, after comparing them with the archives.
compare_reached() {
    component_logs
    authentic "$semantics/abi/report.json" 2097152 abi
    member "$work/tmp/authentic" /logs >"$work/abi.logs"
    [ -d "$work/parents" ] || flow_parents
    [ -d "$work/base" ] || decoder_parents
    same_parents
    mkdir "$work/last" "$work/last.logs"
    cp "$here/$theorem.lean" "$work/last/"
    proof_value "$1" "/$theorem" >"$work/last.logs/$theorem.log" || exit 1
    proof_validate "$work/last" "$work/last.logs"
    printf '%s\n' "$audited" >"$work/audited.json"
    printf '"%s"\n' "$(report_pin abi)" >"$work/identity.json"
    joined link "$work/link.logs" pending "$work/pending.logs" abi "$work/abi.logs" \
        expected "$work/expected.json" previous "$work/previous.json" identity "$work/identity.json" \
        audited "$work/audited.json" >"$work/evidence.json"
    "$semantics_records" reached "$cases" "$1" "$work/evidence.json" "$here/$theorem.lean" >"$work/reached.json"
}

# Compile the closure and the last theorem in $work/proof.
replay_reached() {
    closure
    cp "$here/$theorem.lean" "$work/closure/"
    proof_lean "$lean"
    proof_replay "$work/closure" "$1" "$jobs"
    proof_archive modules "$1/logs" .log >"$work/all.json" || exit 1
    compare_reached "$work/all.json"
    [ "$(sha256 "$work/reached.json")" = "$(report_pin reached)" ] || proof_die 'changed proof transcript'
}

# Each changed proof must fail inside its own theorem.
reject_reached() {
    count=$(proof_archive count "$work/controls.json" /mutations)
    i=0
    while [ "$i" -lt "$count" ]; do
        name=$(jq -r --argjson i "$i" '.mutations[$i][0]' "$work/controls.json")
        "$semantics_records" edit "$cases" "$i" "$here/$theorem.lean" >"$work/tmp/edit"
        proof_split "$work/tmp/edit" "$work/tmp/header" "$work/proof/Changed.lean"
        rm -f "$work/tmp/changed"
        status=0
        (
            cd "$work/proof" || exit 2
            LEAN_PATH="$work/proof" LEAN_NUM_THREADS=1 "$lean/lean" -j1 -s131072 Changed.lean
        ) >"$work/tmp/changed" 2>&1 || status=$?
        [ "$status" = 1 ] || proof_die "unexpected Lean exit for $name"
        # The header has a line number and a name.
        # shellcheck disable=SC2046
        "$semantics_records" reject $(cat "$work/tmp/header") "$work/tmp/changed" >/dev/null
        echo "Rejected altered premise or behavior in $name"
        i=$((i+1))
    done
}

run_reached() {
    paired
    if [ -n "$archive" ]; then
        authentic "$archive/report.json" 4194304 reached "$work/old.json"
        member "$work/old.json" /logs >"$work/all.json"
        compare_reached "$work/all.json"
        cmp -s "$work/old.json" "$work/reached.json" || proof_die 'changed joint proof report'
        echo 'Matched 293 cold replay records, including 12 reached-call claims.'
        return
    fi
    replay_reached "$work/proof"
    proof_json "$work/controls.json" /abi/controls >"$work/claims.json"
    imports=$(proof_value "$work/controls.json" /abi/imports)
    proof_reject "$work/proof" "$imports" "$work/claims.json"
    reject_reached
    mkdir -p "$(dirname "$out")"
    mkdir "$out"
    cp "$work/reached.json" "$out/report.json"
    echo 'Checked all 293 modules and rejected seven false claims and five changed proofs.'
}

"$semantics_records" plan "$cases" >"$work/controls.json"
case $mode in
    flow) [ -n "$out" ] || paired; run_flow ;;
    pending) paired; run_pending ;;
    decode) paired; run_decode ;;
    reached) run_reached ;;
    modules)
        flow_parents
        flow_paths
        decoder_parents
        mkdir "$out"
        cp "$work/base"/*.lean "$out/"
        cp "$work/parents"/*.lean "$out/"
        cp "$work/added"/*.lean "$out/" ;;
    recheck)
        case $recheck in /*) ;; *) recheck=$PWD/$recheck ;; esac
        replay_reached "$recheck"
        echo "Rechecked all $(distinct "$work/closure") parent modules." ;;
    *) run_link ;;
esac
finished=yes
