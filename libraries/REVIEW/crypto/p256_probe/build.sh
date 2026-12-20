#!/bin/sh
# Build the review driver (checked native build). Log in build.log.
K=/Users/takemiyamakoto/soramitsudev/makoto/target/head-d5d61bd/kamotsu
HERE=$(cd "$(dirname "$0")" && pwd)
export XDG_CACHE_HOME=/Users/takemiyamakoto/soramitsudev/makoto/libraries/REVIEW/crypto/.xdg-cache
"$K" --package "$HERE" build > "$HERE/build.log" 2>&1
echo "exit $?" >> "$HERE/build.log"
