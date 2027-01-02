#!/bin/sh
# Eight programs publish the lock of one bounds case at the same moment.
#   dr_publish_check.sh [COMPILER [ROUNDS]]
#       (default target/toolchain/makoto-seed, and 20 rounds)
# See dr_publish_test.mkt. Set PROGRAM to a test program that was built
# before.
# Not every fault is found in every run. A publish that writes in place without
# a pause was found in 3 of 6 runs of 5 rounds. The last round only proves that
# the readers notice a file that stays incomplete until they have looked.
set -eu
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd -P)
cd "$root"
compiler=${1:-target/toolchain/makoto-seed}
rounds=${2:-20}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/publish-check.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

program=${PROGRAM:-$tmp/dr_publish}
if [ ! -x "$program" ]; then
    modules="toolchain/base/diag"
    for name in codes digest files manifest names policy report schema semver sources text toml value; do modules="$modules toolchain/certify/cert_$name"; done
    for name in control git graph lock object strict toml; do modules="$modules toolchain/sources/src_$name"; done
    # The module paths have no blanks.
    # shellcheck disable=SC2086
    sh toolchain/build-tool.sh "$compiler" toolchain/driver/dr_publish_test.mkt "$program" --host \
        --std "byte_index byte_writer bytes decimal directory file_args file_buffer file_snapshot float_shortest fs git_tree hex json little_endian path sha256 unicode utf8" -- $modules
fi
mkdir "$tmp/work"
"$program" race "$tmp/work" "$rounds"
echo "dr_publish: $rounds rounds with other bytes and $rounds with the same bytes, and all readers saw half a file in the round that writes one"
