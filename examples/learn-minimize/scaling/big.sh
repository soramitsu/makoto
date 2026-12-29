#!/bin/sh
# Benchmark arbitrary-precision minimization with the same generated
# package and a warm proof cache for each compiler. Requires BSD time -l.
set -eu
usage() {
    echo "usage: $0 KAMOTSU [PREVIOUS-KAMOTSU]"
    echo 'Run the seeded 64-, 1024- and 16384-bit search study on macOS or BSD.'
    exit "$1"
}
case ${1:-} in -h|--help) usage 0 ;; esac
[ "$#" -eq 1 ] || [ "$#" -eq 2 ] || usage 2 >&2
here=$(CDPATH='' cd "$(dirname "$0")/big/run" && pwd -P)
# shellcheck source=big/run/host.sh
. "$here/host.sh"
work=$(mktemp -d "${TMPDIR:-/tmp}/big-search.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
current=$1
big_build
big_fixture
"$driver" 3
for binary in "$@"; do
    big_measure "$binary" 0 needle 1 - > /dev/null
done
while read -r item budget target; do
    big_measure "$current" 0 "$item" "$budget" "$target"
    if [ "$#" = 2 ]; then big_measure "$2" 1 "$item" "$budget" "$target"; fi
done < "$work/plan"
