#!/usr/bin/env bash
# The verifier and observer must come from the same immutable compiler.
# Keep the independent statement reader and Lean kernel as separate checks.
set -euo pipefail
data=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
here=$(CDPATH='' cd "$data/.." && pwd -P)
formal=$(CDPATH='' cd "$here/../.." && pwd -P)
root=$(CDPATH='' cd "$formal/../.." && pwd -P)
mode=${1:-}
case $mode in service|bounds) shift ;; *) exit 2 ;; esac
usage() {
    printf 'usage: %s_sources.sh --package PATH --ofuda FILE --verifier FILE [--harness FILE] [--lean-path DIR] [--lean-bin DIR] [--mutations]' "$mode"
    if [[ $mode == service ]]; then printf ' [--policy FILE --reviews DIR]'; fi
    printf '\n'
}
invalid() { usage >&2; exit 2; }
package=
archive=
verifier=
harness=
bin=
modules=$formal/.lake/build/lib/lean
tests=plain
policy=
reviews=
while (( $# )); do
    case $1 in
        -h|--help) usage; exit 0 ;;
        --mutations) tests=controls; shift; continue ;;
        --*=*) key=${1%%=*}; value=${1#*=} ;;
        --*) (( $# >= 2 )) || invalid; key=$1; shift; value=$1 ;;
        *) invalid ;;
    esac
    [[ -n $value && $value != --* ]] || invalid
    case $value in /*) ;; *) value=$PWD/$value ;; esac
    case $key in
        --package) package=$value ;;
        --ofuda) archive=$value ;;
        --verifier) verifier=$value ;;
        --harness) harness=$value ;;
        --lean-bin) bin=$value ;;
        --lean-path) modules=$value ;;
        --policy) [[ $mode == service ]] || invalid; policy=$value ;;
        --reviews) [[ $mode == service ]] || invalid; reviews=$value ;;
        *) invalid ;;
    esac
    shift
done
[[ -d $package && -f $archive && -x $verifier && -d $modules ]] || invalid
[[ -z $harness || -x $harness ]] || invalid
[[ ( -z $policy && -z $reviews ) || ( -f $policy && -d $reviews ) ]] || invalid
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-$mode-sources.XXXXXXXX")
work=$(CDPATH='' cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
build() {
    mkdir "$work/$1"
    cp -R "$here/$1"/{Kamotsu.toml,src} "$work/$1/"
    "${KAMOTSU:-kamotsu}" --package "$work/$1" build >&2
}
if [[ -z ${SELECTED_SOURCES:-} ]]; then
    build selected_sources
    SELECTED_SOURCES=$work/selected_sources/target/debug/selected_sources
fi
archive=$(realpath "$archive")
stem=$archive
case ${archive##*/} in *.*) stem=${archive%.*} ;; esac
modules=$(CDPATH='' cd "$modules" && pwd -P)
package=$(CDPATH='' cd "$package" && pwd -P)
cp "$archive" "$work/release.ofuda"
trust=unreviewed
flags=()
if [[ -n $policy ]]; then
    trust=reviewed
    flags=(--policy "$policy" --reviews "$reviews")
else
    # Archived verifiers may predate --unreviewed. Never retry a refusal.
    help_text=$("$verifier" --help 2>&1)
    if [[ $help_text =~ (^|[[:space:]])--unreviewed([[:space:]]|$) ]]; then flags=(--unreviewed); fi
fi
if ! KAMOTSU_EVIDENCE_CACHE=off "$verifier" --message-format json --package "$package" verify \
    ${flags[@]+"${flags[@]}"} "$archive" "$stem" > "$work/events"; then
    tail -c 2000 "$work/events" >&2
    exit 1
fi
"$SELECTED_SOURCES" verify "$work/release.ofuda" "$work/events" makoto-linear "$trust"
if [[ -z ${RECEIPT_IDENTITY:-} ]]; then
    build receipt_identity
    RECEIPT_IDENTITY=$work/receipt_identity/target/debug/receipt_identity
fi
if [[ -z $bin ]]; then
    lean=$(cd "$formal" && lake env which lean)
    bin=${lean%/*}
fi
(
    cd "$root"
    export MAKOTO_AUDIT_PACKAGE=$package MAKOTO_AUDIT_TRACE=$work/syntax
    unset MAKOTO_AUDIT_ARCHIVE MAKOTO_AUDIT_GOAL MAKOTO_AUDIT_GOALS MAKOTO_AUDIT_SELECTOR
    observer=native_proof::audit::export_statement_syntax
    if [[ -n $harness ]]; then
        cp "$harness" "$work/observer"
        "$work/observer" --exact "$observer" --ignored
    else
        cargo test --locked --offline -p kamotsu --lib "$observer" -- --exact --ignored
    fi
)
cmp "$archive" "$work/release.ofuda"
export PATH="$bin:$PATH" LEAN_PATH="$work:$modules:$formal/.lake/build/lib/lean"
cp "$here/StatementRun.lean.in" "$work/Print.lean"
"$RECEIPT_IDENTITY" inputs inventory "$work/syntax" > "$work/input.jsonl"
(cd "$work" && "$bin/lean" -DwarningAsError=true --run Print.lean input.jsonl) > "$work/printed.jsonl"
"$RECEIPT_IDENTITY" compare audit "$work/syntax" "$work/printed.jsonl" "$work/release.ofuda" \
    "$formal/Makoto/Prelude.lean" "$stem.evidence"
"$SELECTED_SOURCES" plan "$mode" "$work/release.ofuda" "$stem.evidence" "$work/syntax" "$data" "$work" "$tests"
cat "$work/progress"
target=ServiceGoals
threads=
if [[ $mode == bounds ]]; then
    target=Bounds
    threads=-j3
    if [[ $tests == controls ]]; then
        (cd "$work" && "$bin/lean" -DwarningAsError=true --run Print.lean edit.jsonl) > "$work/reply.jsonl"
    fi
    "$SELECTED_SOURCES" finish "$work" "$here/BoundsSources.lean.in" "$data/FalseQuotient.lean.in" "$tests"
fi
for name in Defs "$target"; do
    (cd "$work" && "$bin/lean" ${threads:+"$threads"} -DwarningAsError=true -Dlinter.unusedVariables=false \
        -o "$name.olean" "$name.lean" </dev/null && "$bin/leanchecker" "$name" </dev/null)
done
cat "$work/report"
