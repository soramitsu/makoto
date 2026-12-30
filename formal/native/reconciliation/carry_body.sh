#!/bin/sh
# Stage the authenticated Sail and C sources once. The same native
# projection supplies both the decoder extension and the kernel replay.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
usage() {
    echo 'usage: carry_body.sh --sail FILE --snapshot FILE --lean-bin DIR --out NEW_DIR [--bundle FILE] [--controls] [--jobs 1|2]'
    echo '       carry_body.sh --modules --sail FILE --snapshot FILE'
}
invalid() { usage >&2; exit 2; }
sail='' snapshot='' tools='' out='' bundle='' controls=no sites=no modules=no jobs=1
while [ "$#" -gt 0 ]; do
    case $1 in
        -h|--help) usage; exit 0 ;;
        --controls) controls=yes; shift; continue ;;
        --modules) modules=yes; shift; continue ;;
        --*=*) opt=${1%%=*} value=${1#*=}; shift ;;
        --*) test "$#" -ge 2 || invalid; opt=$1 value=$2; shift 2 ;;
        *) invalid ;;
    esac
    test -n "$value" || invalid
    if test "$opt" = --jobs; then
        case $value in 1|2) jobs=$value; continue ;; *) invalid ;; esac
    fi
    case $value in /*) ;; *) value=$PWD/$value ;; esac
    case $opt in
        --sail) sail=$value ;;
        --snapshot) snapshot=$value ;;
        --lean-bin) tools=$value ;;
        --out) out=$value ;;
        --bundle) bundle=$value; sites=yes ;;
        *) invalid ;;
    esac
done
test -n "$sail" && test -n "$snapshot" || invalid
if test "$modules" = yes; then
    test -z "$tools$out$bundle" && test "$controls" = no || invalid
    sites=yes
else
    test -n "$tools" && test -n "$out" || invalid
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd -- "$work" && pwd)
tool() {
    dest=$work/$1
    mkdir "$dest"
    cp -R "$here/$1/src" "$here/$1/Kamotsu.toml" "$dest/"
    "${KAMOTSU:-kamotsu}" --package "$dest" build >&2
    echo "$dest/target/debug/$1"
}
audit=${CARRY_AUDIT:-$(tool carry_audit)}
if test "$modules" = no; then
    "$tools/lean" --version >"$work/version"
    "$audit" version "$work" >/dev/null || { echo 'requires Lean 4.30.0' >&2; exit 1; }
    mkdir "$out"
fi
snap=${SAIL_SNAPSHOT:-$(tool sail_snapshot)}
"$snap" carry "$sail" "$(dirname "$sail")" "$work"
"$snap" snapshot "$snapshot" "$work"
gzip -dc "$work/armv9.c.gz" >"$work/model"
"$snap" model "$work/model" "$work"
body=${BODY_PROGRAMS:-$(tool body_programs)}
grammar=$here/body_programs
rules=$work/rules
"$audit" spec "$grammar/carry-sections.json" >"$rules"
"$body" carry-parts "$rules" "$work/v8_base.sail" \
    "$work/prelude.sail" "$work/armv9.c" >"$work/parts"
"$body" carry-project "$work/parts" "$rules" >"$work/projection"
"$body" carry-module "$work/projection" >"$work/CarryBodyObserved.lean"
if test "$controls" = yes; then
    "$audit" spec "$grammar/carry-edits.json" >"$work/edits"
    "$body" carry-controls "$work/parts" "$rules" "$work/edits" >"$work/CarryBodyControls.lean"
    changes=17
else
    printf '[]' >"$work/edits"
    changes=0
fi
"$audit" modules "$here" "$work" "$sites" "$controls" >"$work/extension"
if test "$modules" = yes; then
    cat "$work/extension"
    exit 0
fi
if test "$sites" = yes; then
    "$audit" bundle "$here" "$bundle" >"$work/all"
    dispatch=${DISPATCH_TABLES:-$(tool dispatch_tables)}
    "$dispatch" closure SailDirect "$work/all" >"$work/reachable"
    "$dispatch" closure SailAddSites "$work/all" >"$work/needed"
    "$audit" closure "$work/all" "$work/reachable" "$work/needed" >"$work/deps"
else
    sh "$here/sail_arguments/project.sh" "$work"
    "$audit" local "$here" "$work" >"$work/deps"
fi
"$audit" join "$work/deps" "$work/extension" >"$work/files"
count=$("$audit" count "$work/files")
echo "Checking $count modules in $out."
kernel=${KERNEL_BUNDLE:-$(tool kernel_bundle)}
mkdir "$out/lean"
"$kernel" plan "$work/files" "$out/lean" >"$out/lean/plan"
export LEAN_NUM_THREADS=1
(cd "$out/lean" && sh "$here/kernel_bundle/replay.sh" "$tools" "$jobs" 131072) >"$work/completed"
"$audit" reports "$out/lean" "$work/files" "$work/completed" >"$work/logs"
verify() {
    "$audit" axioms "$work/logs" "$1" "$work/edits" >"$work/check"
    "$body" axioms "$work/check" >/dev/null
}
verify CarryBodyProof
verify CarryBodyChecked
if test "$sites" = yes; then verify CarryBodySites; fi
if test "$controls" = yes; then verify CarryBodyControls; fi
"$audit" report "$work" "$sites" >"$work/report"
mv "$work/report" "$out/report.json"
echo "Verified AddWithCarry, NZCV and $changes controls."
if test "$sites" = yes; then echo 'Verified substitution at all 181 projected add/subtract sites.'; fi
