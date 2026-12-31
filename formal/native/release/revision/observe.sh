#!/usr/bin/env bash
# Process adapter for the independently pinned repository snapshots.
# Keep raw tree and batch streams separate from commit verification.
set -euo pipefail
if [[ $# != 3 ]]; then echo 'usage: observe.sh READER STAGED_INPUTS MANIFEST_DIRECTORY' >&2; exit 2; fi
reader=$1
work=$2
"$reader" jobs "$work/revision" "$work/refs" "$3" >"$work/jobs"
: >"$work/snapshots"
: >"$work/signatures"
while IFS= read -r -d '' repository; do
    IFS= read -r -d '' commit
    IFS= read -r -d '' pin
    printf %s "$pin" >"$work/pin"
    git -C "$repository" rev-parse --verify "$commit^{commit}" >"$work/resolved"
    if git -C "$repository" verify-commit "$commit" >/dev/null 2>&1; then
        echo true >>"$work/signatures"
    else
        echo false >>"$work/signatures"
    fi
    git -C "$repository" ls-tree -rz --full-tree "$commit" >"$work/tree"
    "$reader" objects "$work/tree" >"$work/objects"
    git -C "$repository" cat-file --batch <"$work/objects" >"$work/batch"
    "$reader" snapshot "$work/tree" "$work/batch" "$work/resolved" "$work/pin" >>"$work/snapshots"
    printf '\n' >>"$work/snapshots"
done <"$work/jobs"
"$reader" join "$work/binding" "$work/ofuda" "$work/replay" "$work/revision" \
    "$work/snapshots" "$work/signatures" >"$work/qualified"
mv "$work/qualified" "$work/binding"
