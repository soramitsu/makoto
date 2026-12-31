#!/bin/sh
# Drive the checked progress plan from one frozen image and its Core.
set -eu
native=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd -P)
usage() {
    echo 'usage: control_bounds.sh --image IMAGE --core CORE --out DIR [--mode bounds|widths|empty|bulk|prefix] [--replay REPORT] [--control DIR]'
}
bad() { usage >&2; exit 2; }
mode=bounds image='' core='' out='' replay='' control=''
while [ "$#" -gt 0 ]; do
    case "$1" in
        -h|--help) usage; exit 0 ;;
        --*=*) key=${1%%=*}; value=${1#*=} ;;
        --*) [ "$#" -gt 1 ] || bad; key=$1; shift; value=$1 ;;
        *) bad ;;
    esac
    case "$key" in
        --image) image=$value ;;
        --core) core=$value ;;
        --out) out=$value ;;
        --mode) mode=$value ;;
        --control) control=$value ;;
        --replay) replay=$value ;;
        *) bad ;;
    esac
    shift
done
[ -n "$image" ] && [ -n "$core" ] && [ -n "$out" ] || bad
case "$mode" in
    bounds) [ -z "$control" ] || bad ;;
    widths|empty|bulk) [ -z "$replay" ] && [ -z "$control" ] || bad ;;
    prefix)
        [ -z "$replay" ] && [ -n "$control" ] || bad
        control=$(CDPATH='' cd "$control" && pwd -P)
        ;;
    *) bad ;;
esac
mkdir -p "$out"
out=$(CDPATH='' cd "$out" && pwd -P)
work=$(mktemp -d "$out/.checking.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
reader=${MAKOTO_IMAGE_READER:-$(literal_build image)}
audit=${MAKOTO_PROGRESS_AUDIT:-$(literal_build release/progress_audit)}
case "$mode" in
    bulk) bulk=${MAKOTO_BULK_PATHS:-$(literal_build release/bulk_paths)} ;;
    *) goals=${MAKOTO_PROGRESS_GOALS:-$(literal_build release/progress_goals)} ;;
esac

# Use the same relative paths as the archived source inventory. Hash
# checker source trees again after Lean, including added or removed files.
sources() (
    cd "$release"
    {
        printf '%s\n' acyclic_progress.sh library_progress.sh control_bounds.sh ControlBounds.lean.inc \
            ../Flow.lean ../flow.sh ../macho.py ../core_binding.py ../image/Kamotsu.toml
        find ../image/src -type f -name '*.mkt'
    } > "$work/inputs"
    "$audit" basenames "$work/inputs" > "$work/base"
    {
        printf '%s\n' progress_goals/Kamotsu.toml progress_audit/Kamotsu.toml progress_goals/Bounds.lean.inc
        printf '%s\n' progress_index/Kamotsu.toml progress_index/schedule.json progress_index/rules.json
        find progress_goals/src progress_audit/src progress_index/src -type f -name '*.mkt'
    } > "$work/packages"
    "$audit" hashes "$work/packages" > "$work/progress"
    cd "$native"
    {
        echo linked_flow/Kamotsu.toml
        find linked_flow/src -type f -name '*.mkt'
    } > "$work/flow"
    "$audit" hashes "$work/flow" > "$work/linked"
    jq -acSjs 'add' "$work/base" "$work/linked" "$work/progress"
)

check_module() (
    name=$1
    shift
    cd "$formal"
    export LEAN_PATH="$out"
    set -- "$@" -DwarningAsError=true -R "$out" -o "$out/$name.olean" "$out/$name.lean"
    if [ "$mode" = prefix ]; then
        export LEAN_PATH="$out:$control"
        log=$out/$name-axioms.log
        lean -j1 "$@" > "$log" || { cat "$log" >&2; exit 1; }
        if grep -Eq 'sorryAx|Lean\.ofReduceBool' "$log"; then
            echo "unexpected native/sorry axiom" >&2
            exit 1
        else
            [ "$?" -eq 1 ] || exit 1
        fi
    else
        lean "$@"
    fi
    leanchecker "$name"
)

cp "$image" "$work/image"
cp "$core" "$work/core"
if [ "$mode" = bounds ]; then sources > "$work/before"; fi
"$reader" index "$work/image" > "$work/index"
"$reader" ranges "$work/image" "$work/core" > "$work/ranges"
"$reader" linkage "$work/image" > "$work/links"
"$audit" facts "$work/index" "$work/ranges" "$work/links" "$work/core" "$work/image" > "$work/view"
if [ "$mode" = empty ]; then
    text=${MAKOTO_TEXT_OBJECT:-$(literal_build text_object)}
    "$text" bindings "$work/index" "$work/image" > "$work/bindings"
    "$audit" constructor "$work/view" "$work/image" "$work/bindings" > "$work/input"
    "$text" empty "$work/input" > "$work/object"
    jq -acSjs '.[0]+{times:.[1].observed.times}' "$work/view" "$work/object" > "$work/extended"
    mv "$work/extended" "$work/view"
fi
"$audit" "$mode" "$work/view" "$work/image" > "$work/packet"
head -n 1 "$work/packet" > "$work/plan"
tail -c "+$((1+$(wc -c < "$work/plan")))" "$work/packet" > "$work/body"
jq -acSj '.data' "$work/plan" > "$work/metadata"
jq -r '.models[]|@tsv' "$work/plan" > "$work/models"
while read -r module path; do
    cp "$release/$path" "$out/$module.lean"
    check_module "$module"
done < "$work/models"

jq -er '.jobs[]|@tsv' "$work/plan" > "$work/jobs"
set --
while read -r module job path; do
    if [ "$job" = bulk ]; then
        cut=$(jq -er .cut "$work/plan")
        head -c "$cut" "$work/body" > "$work/span"
        tail -c "+$((1+cut))" "$work/body" > "$work/text"
        "$bulk" "$work/metadata" "$work/span" "$work/text" "$release/$path" > "$work/generated"
    elif [ "$job" = prefix ]; then
        "$goals" prefix "$work/metadata" "$work/body" "$release/$path" "$work/image" \
            "$release/progress_goals/prefix.lean.inc" > "$work/generated"
    else
        "$goals" "$job" "$work/metadata" "$work/body" "$release/$path" "$work/image" > "$work/generated"
    fi
    head -n 1 "$work/generated" > "$work/$module"
    tail -c "+$((1+$(wc -c < "$work/$module")))" "$work/generated" > "$work/source"
    cp "$work/source" "$out/$module.lean"
    if [ "$job" = widths ]; then check_module "$module" -j1; else check_module "$module"; fi
    cmp "$work/source" "$out/$module.lean"
    set -- "$@" "$work/$module" "$out/$module.lean"
done < "$work/jobs"

if [ "$mode" = bounds ]; then
    "$audit" core "$work/core" > "$work/program"
    sources > "$work/after"
    check=report
    if [ -n "$replay" ]; then check=replay; set -- "$@" "$replay"; fi
    "$audit" "$check" "$work/view" "$work/image" "$work/program" "$work/before" "$work/after" "$@" > "$work/receipt"
    "$audit" bounds-output "$work/receipt" > "$work/report"
    mv "$work/report" "$out/bounds.json"
    jq -er '("transitive","local") as $key | "\($key) \(.[$key].core_entries) Core entries"' "$out/bounds.json"
elif [ "$mode" = prefix ]; then
    "$audit" prefix-proof "$work/view" "$work/image" "$@" > "$work/receipt"
    "$audit" bounds-output "$work/receipt" > "$work/report"
    mv "$work/report" "$out/prefix-control.json"
    jq -er '"\(.abstract_states) compact prefix states, bound \(.bound)"' "$out/prefix-control.json"
else
    check=proof format=output report=$mode-progress.json
    if [ "$mode" = widths ]; then check=width-proof format=width-output report=progress.json; fi
    "$audit" "$check" "$work/image" "$@" > "$work/receipt"
    "$audit" "$format" "$work/receipt" > "$work/display"
    sed '1d' "$work/display" > "$work/report"
    mv "$work/report" "$out/$report"
    head -n 1 "$work/display"
fi
