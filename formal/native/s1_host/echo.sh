#!/bin/sh
# Replay the released Echo statements and rebuild the row sources even
# when the enclosing program proof can reuse their checked objects.
set -eu
claims_pkg=$here/claims
rows_pkg=$native/s1_echo_rows
row_syntax=$here/EchoRowSyntax.lean
if [ -z "${S1_ECHO_ROWS:-}" ]; then S1_ECHO_ROWS=$(build_driver s1_echo_rows); fi
if [ -z "${RECEIPT_IDENTITY:-}" ]; then RECEIPT_IDENTITY=$(build_driver receipt_identity); fi
if [ -z "${S1_CLAIMS_DRIVER:-}" ]; then
    mkdir "$job/claims"
    sh "$claims_pkg/build.sh" "$job/claims"
    S1_CLAIMS_DRIVER=$job/claims/target/debug/s1_claims
fi
export S1_CLAIMS_DRIVER RECEIPT_IDENTITY

echo_packet() {
    mkdir "$1"
    for ext in json ukehi statements; do cp "$claims/echo.$ext" "$1/echo.$ext"; done
    sh "$claims_pkg/bind.sh" echo "$1" "$reviewed/echo.zip" "$1"
}
echo_release() {
    inventory echo "$1/release"
    cmp "$1/echo.json" "$1/release/json"
    cmp "$1/echo.ukehi" "$1/release/ukehi"
    host value "$1/release/result" matched_ids >"$1/ids"
    "$S1_ECHO_ROWS" inventory "$1/rows" "$1/echo.ukehi" "$1/ids" >/dev/null
    if [ "$kind" = scheduler ]; then
        scheduler_inputs "$1"
    else
        cmp "$1/echo.json" "$static/echo.json"
        cmp "$1/echo.json" "$ports/proof/echo.json"
    fi
}
claims_plan() {
    "$S1_ECHO_ROWS" plan "$1" "$before/rows" "$rows_pkg/plans.json" >"$job/request"
    host value "$job/request" proof >"$job/proof"
    host tables "$job/request" "$job" >"$job/tables"
    while read -r family slot module; do
        "$S1_CLAIMS_DRIVER" value_rows "$job/$family.request" "$claims_pkg/plans.json" >"$job/$family.claims"
    done <"$job/tables"
    host base "$job/request" "$job" "$here" >"$job/base"
    host value "$job/base" generated >"$job/first"
    host keys "$job/first" >"$job/names"
    sh "$package/sources.sh" --basis >"$job/known"
    printf 'MakotoPkg.Defs\000' >>"$job/known"
    host text "$before/echo.statements" definitions >>"$job/known"
    printf '\000' >>"$job/known"
    host wire "$job/first" >>"$job/known"
}
generate_rows() {
    : >"$job/generated"
    while read -r family slot module; do
        lean_run --run "$row_syntax" "$tree/echo.json" "$slot" >"$job/syntax" ||
            { tail -c 3500 "$job/syntax" >&2; exit 1; }
        "$S1_ECHO_ROWS" "$family" "$job/syntax" "$job/$family.rows" >"$job/output"
        host keys "$job/output" >>"$job/generated"
        host wire "$job/output" >>"$job/known"
    done <"$job/tables"
}
port_cache() (
    tree=$1
    mkdir "$tree"
    # Rebuild Termination even when the supplied static cache has an
    # object for it. The rest of this parent set is shared with that cache.
    cp "$job/names" "$job/base-names"
    echo MakotoPkg.Defs >>"$job/base-names"
    roots=$(tr '\n' ' ' <"$job/base-names")
    calls sources "$roots" "$job/known" "$here" >"$job/full"
    host without "$job/full" "$job/base-names" >"$job/sources"
    echo Makoto.Proof.Termination >"$job/pending"
    jobs=1
    replay "$(absolute "$static")"
)
# A ports proof is extended from the two closures. Every source present
# in both must agree. Never silently replace an object from the first run.
extend_tree() (
    stage=$job/$1
    mkdir "$stage"
    "$S1_PACKAGE" stage "$job/sources" "$stage" >"$job/layers-in"
    : >"$job/selected"
    while IFS= read -r layer; do
        for name in $layer; do
            file=$(printf %s "$name" | tr . /)
            if [ -f "$tree/$file.lean" ]; then
                cmp "$tree/$file.lean" "$stage/$file.lean" >&2
                test -f "$tree/$file.olean"
                continue
            fi
            mkdir -p "$(dirname "$tree/$file")"
            cp "$stage/$file.lean" "$tree/$file.lean"
            if [ "$1" = imports ]; then
                link_parent "$name" "$static" >&2
            else
                printf '%s ' "$name"
                echo "$name" >>"$job/selected"
            fi
        done
        printf '\n'
    done <"$job/layers-in" >"$job/layers"
    if [ "$1" = imports ]; then exit 0; fi
    LC_ALL=C sort "$job/selected" >"$job/did"
    LC_ALL=C sort "$job/generated" >"$job/want"
    cmp "$job/want" "$job/did"
    sh "$package/replay.sh" "$tree" "$job" "$jobs"
    cat "$job/audit"
)
table_proofs() {
    claims_plan "$task"
    if [ "$task" = ports ]; then
        cmp "$static/echo.json" "$before/echo.json"
        static=$(absolute "$static")
        mkdir "$work"
        work=$(absolute "$work")
        checked=$work/parents
        port_cache "$checked"
        tree=$work/proof
    else
        tree=$work
    fi
    mkdir "$job/claims-base"
    "$S1_CLAIMS_DRIVER" job-stage "$job/base" "$job/claims-base" echo-base "$before/echo.statements" >/dev/null
    sh "$claims_pkg/replay.sh" "$job/claims-base" "$tree" "$(absolute "$checked")"
    tree=$(absolute "$tree")
    if [ "$task" = ports ]; then
        host names "$job/proof" dependencies >"$job/import-roots"
        deps=$(tr '\n' ' ' <"$job/import-roots")
        closure "$deps"
        extend_tree imports
    fi
    cp "$before/echo.json" "$tree/echo.json"
    if [ -s "$job/tables" ]; then
        generate_rows
        host names "$job/proof" extra >>"$job/generated"
        host names "$job/proof" conclusions >"$job/targets"
        host names "$job/proof" imports >"$job/roots"
        calls theorems "$job/roots" "$job/generated" "$job/targets" >"$job/check.lean"
        roots=$(tr '\n' ' ' <"$job/generated")
        calls sources "$roots" "$job/known" "$here" >"$job/sources"
        extend_tree rows
    fi
    host value "$job/proof" probes >"$job/expected"
    host keys "$job/expected" >"$job/probes"
    while IFS= read -r probe; do
        lean_run --run "$here/$probe.lean" "$tree/echo.json" </dev/null >"$job/observed" ||
            { tail -c 3500 "$job/observed" >&2; exit 1; }
        host probe "$job/expected" "$probe" "$job/observed"
        cmp "$tree/echo.json" "$before/echo.json"
    done <"$job/probes"
    if [ "$task" = ports ]; then cmp "$static/echo.json" "$before/echo.json"; fi
}
program_proofs() {
    echo_release "$before"
    claims_plan echo-rows
    case "$task" in
        echo-program) set -- "$ports/proof" "$static" "$stats" "$transfer" "$questions/lean";;
        echo-boundaries|echo-worker) set -- "$proof";;
        echo-service) set -- "$boundaries" "$network";;
        echo-interleave) set -- "$boundaries" "$network" "$service";;
        echo-inner) set -- "$boundaries" "$network" "$schedule";;
        echo-turn) set -- "$boundaries" "$network" "$inner";;
        echo-parent) set -- "$boundaries" "$network" "$turn";;
        echo-records) set -- "$boundaries" "$network" "$parent";;
        *) fail "unknown Echo proof $task";;
    esac
    if [ "$kind" = extend ]; then
        for dir in "$@"; do check_core "$before/echo.json" "$dir/echo.json"; done
    fi
    tree=$(absolute "$1")
    generate_rows
    calls sources 'EchoProgramRelease HostReadyInputs' "$job/known" "$here" >"$job/prior"
    host wire "$job/prior" >"$job/wire"
    calls replay echo-program "$job/wire" >"$job/stage"
    if [ "$kind" = program ]; then
        cp "$job/prior" "$job/sources"
        host names "$job/stage" pending >"$job/pending"
        set -- "$(absolute "$1")" "$(absolute "$2")" "$(absolute "$3")" "$(absolute "$4")" "$(absolute "$5")"
    else
        host keys "$job/prior" >"$job/keys"
        calls extend "$task" "$job/keys" "$here" >"$job/stage"
        host value "$job/stage" checked >"$job/extra"
        host value "$job/stage" pending >"$job/new"
        host keys "$job/new" >"$job/pending"
        host combine "$job/prior" "$job/extra" >"$job/parents"
        host combine "$job/parents" "$job/new" >"$job/sources"
        case "$#" in
            1) set -- "$(absolute "$1")";;
            2) set -- "$(absolute "$1")" "$(absolute "$2")";;
            3) set -- "$(absolute "$3")";;
        esac
    fi
    host text "$job/stage" audit >"$job/check.lean"
    mkdir "$work"
    tree=$(absolute "$work")
    cp "$before/echo.json" "$tree/echo.json"
    replay "$@"
    plan_names probes >"$job/probes"
    while IFS= read -r probe; do check_probe "$probe" "$tree/echo.json" </dev/null; done <"$job/probes"
    check_core "$before/echo.json" "$tree/echo.json"
}
before=$job/before
echo_packet "$before"
case "$kind" in
    tables) table_proofs;;
    scheduler)
        . "$host_pkg/scheduler.sh"
        scheduler_echo;;
    *) program_proofs;;
esac
echo_packet "$job/after"
if [ "$kind" != tables ]; then echo_release "$job/after"; fi
for file in echo.json echo.ukehi echo.statements ofuda rows; do cmp "$before/$file" "$job/after/$file"; done
