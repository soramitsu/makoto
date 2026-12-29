#!/bin/sh
# Rebind archived scalar completion proofs to newly emitted linked bytes.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() { echo 'usage: scalar_equivalence.sh IMAGE CORE REFERENCE OUT'; }
case ${1:-} in -h|--help) usage; exit 0 ;; esac
[ "$#" -eq 4 ] || { usage >&2; exit 2; }
image=$1
core=$2
reference=$(CDPATH='' cd -- "$3" && pwd -P)
out=$4
tmp=$(mktemp -d "${TMPDIR:-/tmp}/scalar-transfer.XXXXXXXX")
pending=
trap 'rm -rf "$tmp"; if [ -n "${pending:-}" ]; then rm -f "$pending"; fi' EXIT
trap 'exit 1' HUP INT TERM
build() {
    label=${1##*/}
    mkdir "$tmp/$label"
    cp -R "$here/$1/Kamotsu.toml" "$here/$1/src" "$tmp/$label/"
    if [ "$label" = slot_claims ]; then
        mkdir "$tmp/term_bindings"
        cp -R "$here/term_bindings/src" "$here/term_bindings/Kamotsu.toml" "$tmp/term_bindings/"
    fi
    "${KAMOTSU:-kamotsu}" --package "$tmp/$label" build >&2
    echo "$tmp/$label/target/debug/$label"
}
checker=${MAKOTO_SLOT_CLAIMS:-$(build slot_claims)}
"$checker" --pinned "$reference" > "$tmp/catalog"
reader=${MAKOTO_IMAGE_READER:-$(build ../image)}
mkdir "$tmp/jobs"
cp "$image" "$tmp/jobs/image"
cp "$core" "$tmp/jobs/core"
"$reader" ranges "$tmp/jobs/image" "$tmp/jobs/core" > "$tmp/jobs/ranges"
"${PYTHON:-python3}" -IB "$here/link_slot_memory.py" --scalar-observations \
    "$tmp/jobs/image" "$tmp/jobs/core" "$tmp/catalog" "$tmp/jobs"
"$checker" --match "$reference" "$tmp/jobs" > "$tmp/receipt"
cmp "$tmp/jobs/image" "$image"
cmp "$tmp/jobs/core" "$core"
mkdir -p "$out"
[ ! -d "$out/scalar-progress.json" ] || exit 1
pending=$(mktemp "$out/.scalar-progress.XXXXXXXX")
cp "$tmp/receipt" "$pending"
mv -f "$pending" "$out/scalar-progress.json"
pending=
echo "Identical scalar execution proofs: $(jq -r '.entries | length' "$tmp/receipt")"
