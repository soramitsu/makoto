#!/usr/bin/env bash
# Reuse the batch verifier and the trusted benchmark's threaded build
# commands. No archived executable or command line is run.
set -euo pipefail
# shellcheck source=release_host.sh
source "$(dirname "$0")/release_host.sh"
case $#/${1:-} in
    3/source|2/relink) ;;
    *) echo 'usage: adaptive_replay.sh source ROOT TOOLS | relink FOLDER' >&2; exit 2 ;;
esac
count_init
release=${BATCH_RELEASE:-$(build_reader batch_release)}
family=adaptive
mkdir "$work/archive"
if [[ $1 == source ]]; then
    tools=$3
    freeze_tools
    private_copy "$2/package" "$work/archive/package"
    cp "$2/kernel.c" "$work/archive/"
    echo '{}' >"$work/projection"
    verify_source
    cat "$work/source"
else
    cp "$2/"{main.rs,selfcheck.rs,oracles.rs,timing.rs,kernel.c,kernel.o,measure} "$work/archive/"
    benchmark mixes --recipe >"$work/recipe"
    echo '{"thread_cpu":true}' >"$work/manifest"
    rebuild_image
    cat "$work/rebuild"
fi
