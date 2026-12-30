#!/bin/sh
# Replay native groups whose observers no longer need the Core interpreter.
set -eu
usage() {
    echo 'usage: normal_effects.sh adapter IMAGE OUT'
    echo '       normal_effects.sh sha IMAGE CORE OUT'
}
case ${1-} in
    -h|--help) usage; exit 0 ;;
    adapter) [ "$#" = 3 ] || { usage >&2; exit 2; }; out=$3 ;;
    sha) [ "$#" = 4 ] || { usage >&2; exit 2; }; out=$4 ;;
    *) usage >&2; exit 2 ;;
esac
native=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/normal-effects.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd "$work" && pwd -P)
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
checker=${MAKOTO_EFFECT_GROUPS:-$(literal_build release/effect_groups)}
MAKOTO_IMAGE_READER=${MAKOTO_IMAGE_READER:-$(literal_build image)}
export MAKOTO_IMAGE_READER
cp "$2" "$work/image"
mkdir "$work/proofs"
if [ "$1" = adapter ]; then
    printf '["_norito_generated_main"]' >"$work/entry"
    "$MAKOTO_IMAGE_READER" code "$work/image" "$work/entry" >"$work/code"
    "$checker" adapter-image "$work/code" "$release/progress.lean.inc" \
        "$release/normal_effects.lean.inc" >"$work/adapter"
    input=$work/proofs/NativeUnitAdapter.lean
    jq -ejr '.[0]' "$work/adapter" >"$input"
    sh "$release/guard_observer/compile.sh" "$input" "$work/proofs" \
        "$work/proofs:$formal/.lake/build/lib/lean" >&2
    "$checker" adapter-report "$work/adapter" "$input" >"$work/result"
else
    cp "$3" "$work/core"
    MAKOTO_CORE_TABLES=${MAKOTO_CORE_TABLES:-$(literal_build core_tables)}
    MAKOTO_INITIAL_EFFECTS=${MAKOTO_INITIAL_EFFECTS:-$(literal_build initial_effects)}
    MAKOTO_SHA_WRAPPERS=${MAKOTO_SHA_WRAPPERS:-$(literal_build sha_wrappers)}
    export MAKOTO_CORE_TABLES MAKOTO_INITIAL_EFFECTS MAKOTO_SHA_WRAPPERS
    # Admit each prerequisite before passing any names to the closed tests.
    lift() {
        module=$1
        folder=$2
        shift 2
        sh "$native/$module/check.sh" "$@" "$work/image" "$work/core" \
            "$work/proofs/$folder" >>"$work/batches"
        jq -cs add "$work/batches" >"$work/rows"
        "$checker" sha-prefix "$work/rows" >"$work/available"
    }
    lift padding_effects sha-padding
    lift initial_effects sha-initial
    lift compression sha-compress
    lift update_effects sha-update
    lift sha_wrappers sha-final
    lift sha_wrappers sha-digest --digest
    sh "$native/sha_wrappers/check.sh" --tests "$work/image" "$work/core" \
        "$work/available" "$work/proofs/sha-tests" >>"$work/batches"
    jq -cs add "$work/batches" >"$work/rows"
    "$checker" sha-all "$work/rows" "$work/core" >"$work/result"
fi
mkdir -p -- "$out"
cp -R "$work/proofs/." "$out/"
cat "$work/result"
