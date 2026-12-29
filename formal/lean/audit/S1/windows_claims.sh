#!/bin/sh
# Compare the original ordered Ukehi statements and replay the direct
# proofs. All packet, plan, receipt and coverage checks run in Makoto.
set -eu
set -f
usage() {
    echo 'Usage: sh windows_claims.sh --work NEW --inputs DIR --reviewed DIR'
    echo '       [--part all|stats|files|tls] [--provider DIR] [--checked DIR]'
}
fail() { echo "$*" >&2; exit 2; }
work='' inputs='' reviewed='' provider='' checked='' part=all
while [ "$#" -gt 0 ]; do
    case "$1" in --help|-h) usage; exit 0;; esac
    [ "$#" -ge 2 ] && [ -n "$2" ] || fail "missing value for $1"
    case "$1" in
        --work) work=$2;;
        --inputs) inputs=$2;;
        --reviewed) reviewed=$2;;
        --provider) provider=$2;;
        --checked) checked=$2;;
        --part) part=$2;;
        *) fail "unknown option $1";;
    esac
    shift 2
done
if [ -z "$work" ] || [ -z "$inputs" ] || [ -z "$reviewed" ]; then usage >&2; exit 2; fi
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
root=$(CDPATH='' cd -- "$here/../../../.." && pwd)
case "$part" in
    files) exec sh "$here/files.sh" --inputs "$inputs" --reviewed "$reviewed" --work "$work";;
    stats) names='echo';;
    tls) names=tls;;
    all) names='gate files echo crypto tls';;
    *) fail "unknown proof part $part";;
esac
if [ "$part" != stats ] && [ -z "$provider" ]; then fail '--provider is required for the provider releases'; fi
[ -n "$checked" ] || fail '--checked is required for replaying generated modules'
absolute() { (CDPATH='' cd -- "$1" && pwd -P); }
inputs=$(absolute "$inputs")
checked=$(absolute "$checked")
if [ -e "$work" ]; then fail 'expected a new work directory'; fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ -z "${S1_GOALS:-}" ]; then S1_GOALS=$(sh "$here/service_build.sh" s1_goals "$tmp"); fi
if [ -z "${S1_CONTRACTS:-}" ]; then S1_CONTRACTS=$(sh "$here/service_build.sh" s1_contracts "$tmp"); fi
if [ -z "${S1_CALLS:-}" ]; then S1_CALLS=$(sh "$here/service_build.sh" s1_calls "$tmp"); fi
if [ -z "${RECEIPT_IDENTITY:-}" ]; then RECEIPT_IDENTITY=$(sh "$here/service_build.sh" receipt_identity "$tmp"); fi
if [ -z "${S1_CLAIMS_DRIVER:-}" ]; then
    mkdir "$tmp/claims"
    sh "$here/claims/build.sh" "$tmp/claims" >&2
    S1_CLAIMS_DRIVER=$tmp/claims/target/debug/s1_claims
fi
export S1_GOALS S1_CONTRACTS S1_CALLS RECEIPT_IDENTITY S1_CLAIMS_DRIVER
claims=$S1_CLAIMS_DRIVER
prelude=$root/formal/lean/Makoto/Prelude.lean
mkdir "$work"
work=$(absolute "$work")
tree=$work/source
sh "$root/formal/native/raw_runs/prepare_goal.sh" "$root" "$tree"
examples=$tree/crates/ukehi/examples
cp "$here/real_goals.rs" "$examples/"
"$claims" printer "$examples/data_goal.rs" >"$examples/real_goals_printer.inc"
set --
for name in $names; do
    cp "$inputs/$name.json" "$work/"
    set -- "$@" "$work/$name.json"
done
(
    cd "$tree"
    CARGO_TARGET_DIR=$tree/target cargo run -q --locked --offline -j2 -p ukehi --example real_goals \
        -- --declarations --statements --rules-2 "$@"
)
report=$inputs/../report.json
if [ -f "$report" ]; then cp "$report" "$tmp/report"; else printf 'null' >"$tmp/report"; fi
prove() {
    sh "$here/claims/prove.sh" "$1" "$name" "$folder" "$checked" "$folder/$2" "$packet" "${3:-}"
}
for name in $names; do
    folder=$work
    if [ "$part" = all ]; then
        folder=$work/$name
        mkdir "$folder"
        for ext in json ukehi statements; do cp "$work/$name.$ext" "$folder/"; done
    fi
    packet=$tmp/$name
    mkdir "$packet"
    case "$name" in crypto|tls) zip=$provider/$name.zip;; *) zip=$reviewed/$name.zip;; esac
    sh "$here/claims/bind.sh" "$name" "$folder" "$zip" "$packet"
    if [ "$part" = all ]; then
        original=$inputs/$name.json.lean-observation
        cp "$original" "$packet/observation"
        "$S1_GOALS" --declarations "$name" "$folder/$name.json" "$folder/$name.ukehi" \
            "$packet/observation" >"$tmp/$name.cmp"
    fi
    case "$name" in
        gate)
            sh "$here/gate.sh" --inputs "$folder" --gate "$zip" --work "$folder/proof"
            prove values values "$folder/proof/ids.json"
            "$claims" job-combine "$folder/proof/ids.json" "$folder/values/ids.json" >"$tmp/$name.ids";;
        files)
            sh "$here/files.sh" --inputs "$folder" --reviewed "$reviewed" --work "$folder/proof"
            cp "$folder/proof/ids.json" "$tmp/$name.ids";;
        echo)
            prove stats proof
            if [ "$part" = all ]; then
                prove echo paths
                "$claims" job-combine "$folder/proof/ids.json" "$folder/paths/ids.json" >"$packet/prior"
                prove values values "$packet/prior"
                "$claims" job-combine "$packet/prior" "$folder/values/ids.json" >"$tmp/$name.ids"
            fi;;
        crypto|tls)
            prove "$name" proof
            cp "$folder/proof/ids.json" "$tmp/$name.ids";;
    esac
    cmp "$inputs/$name.json" "$folder/$name.json"
    cmp "$zip" "$packet/archive"
    cmp "$prelude" "$tree/formal/lean/Makoto/Prelude.lean"
    if [ "$part" = all ]; then
        for ext in json ukehi statements; do cmp "$work/$name.$ext" "$folder/$name.$ext"; done
        cmp "$original" "$packet/observation"
        cp "$folder/$name.ukehi" "$tmp/"
        cp "$packet/ofuda" "$tmp/$name.ofuda"
    fi
done
if [ "$part" = all ]; then
    if [ -f "$report" ]; then cmp "$report" "$tmp/report"; fi
    "$claims" coverage "$tmp/report" "$tmp" "$work/coverage.json"
fi
