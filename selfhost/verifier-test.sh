#!/bin/sh
# Recreate each verifier's exact compiler input under its package lock.
# The Makoto checker derives the statement archives from these bytes.
set -eu
bin=$1
derive=$bin/makoto-derive
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-verifiers.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
verify_tool() {
    "$bin/makoto-package" locked "$bin/tool-build/$2" "$bin/$1.seed.lock" > "$tmp/input"
    "$derive" qualified "$tmp/input" "$here/$1.qualification"
    # The built tool's manifest is separate from the release observer's
    # manifest. Bind that exact closure to the same statement archive.
    "$derive" source-binary-input-v1 "$bin/tool-build/$2" "$here/source-pinned/$1.binary" > "$tmp/proved"
    cmp "$tmp/input" "$tmp/proved"
}
verify_tool claims claims
verify_tool examples regenerate
verify_tool audit audit
