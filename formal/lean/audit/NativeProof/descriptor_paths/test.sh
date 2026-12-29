#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/descriptor-paths.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z ${DESCRIPTOR_PATHS:-} ]]; then
    cp -R "$here/"{Kamotsu.toml,src} "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    DESCRIPTOR_PATHS=$work/target/debug/descriptor_paths
fi

reject() {
    local rc=0
    "$DESCRIPTOR_PATHS" "$1" "$2" >"$work/actual" 2>"$work/error" || rc=$?
    test "$rc" -eq 1
    test ! -s "$work/actual"
}

# Five terminating paths share a straight-line instruction on one arm.
printf '1a\n2step\n1b\n\n1a\n2step\n0b\n\n0a\n1c\n\n0a\n0c\n1d\n\n0a\n0c\n0d\n\n' >"$work/traces"
printf '(.a\n  (.step\n    (.b\n    .finish\n    .finish))\n  (.c\n    .finish\n    (.d\n      .finish\n      .finish)))' >"$work/expected"
"$DESCRIPTOR_PATHS" tree "$work/traces" >"$work/actual"
cmp "$work/expected" "$work/actual"
for edit in '2s/step/other/' '3s/1b/0b/' '1s/1a/2a/' '1,4d' '$d'; do
    sed "$edit" "$work/traces" >"$work/bad"
    reject tree "$work/bad"
done

printf '%s' '[[[1,[[0,0]]]],[[2,[[1,0],[1,1]]]],[],[],[]]' >"$work/paths"
printf '[\n    [(1, [(0, 0)])],\n    [(2, [(1, 0), (1, 1)])],\n    [],\n    [],\n    []]' >"$work/expected"
"$DESCRIPTOR_PATHS" paths "$work/paths" >"$work/actual"
cmp "$work/expected" "$work/actual"
reject bypasses "$work/paths"
for link in '[0,2]' '[42,0]' '[1]' '[0,0,0]'; do
    printf '[[[1,[%s]]],[],[],[],[]]' "$link" >"$work/bad"
    reject paths "$work/bad"
done
echo 'Matched the shared control tree and Lean field links. Rejected ten malformed inputs.'
