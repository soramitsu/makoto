#!/bin/sh
# Reference output from independent hardware double operations, nearest-even,
# with gradual underflow. One line per pair gives +, -, *, /, uint64-to-double
# as unsigned decimal bit patterns. X denotes a nonfinite operand or result.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/binary64.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
"${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
cd "$tmp"
./target/debug/float_check > actual
shasum -a 256 -c <<'HASH'
17314447bb2707ee2fb34153db64d2eb4a26a95873e781d3007e3fdfce03479e  actual
HASH
