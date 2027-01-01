# shellcheck shell=sh
# Shared by benchmark.sh and probes.sh, which set `example` to this
# directory. Uses the tools in target/toolchain or MAKOTO_TOOLS.
root=$(CDPATH='' cd "$example/../.." && pwd -P)
MAKOTO_TOOLS=${MAKOTO_TOOLS:-$root/target/toolchain}
export MAKOTO_TOOLS
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-photometry.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
finish() { for job in $jobs; do wait "$job"; done; jobs=''; }
jobs=''
if [ -z "${LEARN_PARTS:-}" ]; then
    LEARN_PARTS=$tmp/parts
    mkdir "$LEARN_PARTS"
    for name in link general-learn-input exam-input general-digests; do
        sh "$root/toolchain/learn/plane/build.sh" "$MAKOTO_TOOLS/makoto-seed" "$LEARN_PARTS/$name" "$name" & jobs="$jobs $!"
    done
    finish
fi
export LEARN_PARTS

# fit MODULE NAME OPTION... writes $tmp/NAME or $tmp/NAME.log
fit() {
    module=$1 name=$2
    shift 2
    error=0
    case $module in
        exposure) item=band ;;
        contrast) item=distance ;;
        meter) item=score ;;
        calibration) item=corrected error=1 ;;
    esac
    sh "$root/toolchain/learn/general/learn.sh" "$example" --item "$module::$item" --as "$module::preview" \
        --max-error "$error" --compare --out "$tmp/$name" "$@" > "$tmp/$name.log" 2>&1
}
# The kind of model, the number of exact inputs and all inputs.
outcome() {
    sed -n 's/.*"family":"\([a-z-]*\)","selected_trial.*"check":{"inputs":\([0-9]*\),.*"exact":\([0-9]*\),"max_error":\([0-9]*\).*/\1, exact on \3 of \2 inputs, largest error \4/p' \
        "$tmp/$1/learn.json"
}
