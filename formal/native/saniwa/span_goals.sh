#!/usr/bin/env bash
# shellcheck source-path=SCRIPTDIR
# Reconstruct portable field and byte writer goals from a linked artifact.
set -euo pipefail
umask 077
here=$(cd "$(dirname "$0")" && pwd -P)
# shellcheck source=readers.sh
source "$here/readers.sh"
# shellcheck source=span_bridge/operations.sh
source "$here/span_bridge/operations.sh"
usage() {
    echo 'usage: bash span_goals.sh {spans|span-transfer|bridge} IMAGE CORE' >&2
    exit 2
}
(( $# == 3 )) || usage
case $1 in
    spans|span-transfer|bridge) ;;
    *) usage ;;
esac
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$work/job"
cp "$2" "$work/job/image"
cp "$3" "$work/job/core"
span_tools
span_declarations "$work/job" "$1"
cat "$work/job/source"
