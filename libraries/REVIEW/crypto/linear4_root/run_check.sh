#!/bin/sh
# Re-prove the 0.1 libraries through this 0.2 root. Writes check.log next to this script.
K=/Users/takemiyamakoto/soramitsudev/makoto/target/head-d5d61bd/kamotsu
HERE=$(cd "$(dirname "$0")" && pwd)
export XDG_CACHE_HOME=/Users/takemiyamakoto/soramitsudev/makoto/libraries/REVIEW/crypto/.xdg-cache
"$K" --package "$HERE" check > "$HERE/check.log" 2>&1
echo "exit $?" >> "$HERE/check.log"
