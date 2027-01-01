#!/bin/sh
# The independent table enumerates both child stumps at each possible
# root. Compare every branch and leaf as well as replaying the labels.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
seed=${1:-$here/../../../target/toolchain/makoto-seed}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-action.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
sh "$here/../hidden-build.sh" "$seed" action "$tmp/study" "$tmp/tests"
"$tmp/tests"
"$tmp/study" > "$tmp/truth"
head -n 256 "$tmp/truth" > "$tmp/three"
diff -u "$here/truth.txt" "$tmp/three"
tail -n +257 "$tmp/truth" > "$tmp/four"
test "$(wc -l < "$tmp/four")" -eq 65536
if command -v sha256sum >/dev/null 2>&1; then
    digest=$(sha256sum < "$tmp/four")
else
    digest=$(shasum -a 256 < "$tmp/four")
fi
if [ "${digest%% *}" != 0aea78405582b5d9cdd120216d50b6083be257db6b4e1af3276822c66d5fee62 ]; then
    echo "unexpected four-bit action trees: $digest" >&2
    exit 1
fi
echo 'Action trees matched all 65,792 three-bit and four-bit tables and 1,050,624 predictions.'
