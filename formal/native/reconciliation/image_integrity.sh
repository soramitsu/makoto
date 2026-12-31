#!/bin/sh
# Read retained links as data. The native command owns parsing, snapshots,
# pin selection, signature and literal checks, and the final JSON report.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
source_dir=$here/image_fields
if test -n "${IMAGE_FIELDS:-}"; then
    exec "$IMAGE_FIELDS" command "$source_dir/links.sha256" "$@"
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cp -R "$source_dir/src" "$source_dir/Kamotsu.toml" "$work/"
"${KAMOTSU:-kamotsu}" --package "$work" build >&2
"$work/target/debug/image_fields" command "$source_dir/links.sha256" "$@"
