#!/usr/bin/env bash
# Reuse the batch verifier and the trusted benchmark's threaded C command.
# No archived executable or command line is run.
#   source ROOT TOOLS     replay the release and its locked build
#   image FOLDER RECORD   rebuild the C object and check the archived image
#                         against the recorded digests of its files
set -euo pipefail
# shellcheck source=release_host.sh
source "$(dirname "$0")/release_host.sh"
case $#/${1:-} in
    3/source|3/image) ;;
    */relink)
        echo 'adaptive_replay.sh: the archived Rust caller cannot be linked again, use image FOLDER RECORD' >&2
        exit 1 ;;
    *) echo 'usage: adaptive_replay.sh source ROOT TOOLS | image FOLDER RECORD' >&2; exit 2 ;;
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
    cp "$3" "$work/manifest"
    jq -e '.thread_cpu == true' "$work/manifest" >/dev/null || {
        echo 'adaptive_replay.sh: the record does not name the threaded clock' >&2
        exit 1
    }
    check_image
    cat "$work/image"
fi
