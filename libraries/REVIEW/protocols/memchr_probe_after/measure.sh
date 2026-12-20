#!/bin/sh
# Review F5 after the fix: worst case of memchr::find / rfind with the needle
# bounded by MAX_NEEDLE (128). The cost is linear in the haystack; longer needles
# are refused before the call (exit 3, as the contract demands).
# Build: XDG_CACHE_HOME=$PWD/target/xdg-cache $K --package . build
P=$(dirname "$0")/target/debug/memchr_probe_after
"$P" 65536 64
"$P" 262144 128
"$P" 1048576 128
"$P" 4194304 128
"$P" 1048576 1024
"$P" 1048576 4096
