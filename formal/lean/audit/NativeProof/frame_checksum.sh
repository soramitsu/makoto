#!/bin/sh
# Regenerate the declarations and require both source edits to fail at sf_step.
set -eu
package=
harness=
usage() {
    echo "usage: $0 --package PATH [--harness TEST_BINARY]" >&2
    exit "$1"
}
while [ "$#" -gt 0 ]; do
    case $1 in
        -h|--help) usage 0 ;;
        --package) [ "$#" -ge 2 ] || usage 2; package=$2; shift 2 ;;
        --package=*) package=${1#*=}; shift ;;
        --harness) [ "$#" -ge 2 ] || usage 2; harness=$2; shift 2 ;;
        --harness=*) harness=${1#*=}; shift ;;
        *) usage 2 ;;
    esac
done
[ -n "$package" ] || usage 2
package=$(CDPATH='' cd "$package" && pwd -P)
if [ -n "$harness" ]; then
    case $harness in /*) ;; *) harness=$PWD/$harness ;; esac
    [ -x "$harness" ] || usage 2
fi
. "$(dirname "$0")/probe.sh"
mkdir "$work/MakotoPkg"
test_name=native_proof::frames::transport::audit::export_regenerated_frame_declarations
(
    cd "$root"
    export KAMOTSU_FRAME_SOURCE="$package" KAMOTSU_FRAME_DEFINITIONS="$work/MakotoPkg/Defs.lean"
    if [ -n "$harness" ]; then
        "$harness" --exact "$test_name" --ignored
    else
        cargo test --locked --offline -p kamotsu --lib "$test_name" -- --exact --ignored
    fi
)
cp "$here/FrameChecksum.lean.inc" "$work/Checked.lean"
cd "$work"
cp MakotoPkg/Defs.lean original
check_lean Checked
for mode in checksum continued; do
    "$probe" "$mode" original > MakotoPkg/Defs.lean
    compile_defs
    if "$lean" -DwarningAsError=true -o Checked.olean Checked.lean > log 2>&1 ||
        ! grep -q 'unsolved goals' log || ! grep -q 'sf_step' log; then
        cat log >&2
        echo "expected refusal at the modified $mode step" >&2
        exit 1
    fi
done
digest=$("$probe" digest original)
printf 'Checked checksum on arbitrary byte slices against declarations sha256:%s; rejected the changed index and recursive seed.\n' "$digest"
