#!/bin/sh
# Keep each change relative to the original observation. A path that no
# longer selects its expected input must fail before the Lean check.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/s1-controls.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
"$here/build.sh" "$tmp"
cd "$tmp"
cat > raw <<'JSON'
{"read":[{"Copy":3},{"Move":4},null]}
JSON
cat > valid <<'JSON'
[
  ["copied",["read",1],"set",{"Move":4},{"Copy":4}],
  ["stale",["read",1],"copy",["read",0]],
  ["removed",["read"],"remove",1]
]
JSON
cat > expected <<'JSON'
[["copied",{"read":[{"Copy":3},{"Copy":4},null]}],["stale",{"read":[{"Copy":3},{"Copy":3},null]}],["removed",{"read":[{"Copy":3},null]}]]
JSON
target/debug/s1_controls raw valid > result
diff -u expected result
for edit in 's/"read"/"missing"/' 's/"Move":4/"Move":3/' 's/"Copy":4/"Move":4/' \
    's/"copy"/"bad"/' 's/"remove",1/"remove",3/' 's/"read",0/"read",1/'; do
    sed "$edit" valid > bad
    if cmp -s valid bad || target/debug/s1_controls raw bad > out 2> error; then
        echo "Expected a rejected change for $edit" >&2
        exit 1
    fi
    grep -q 'invalid S1 Core mutation' error
done
echo "S1 Core changes and stale input checks passed."
