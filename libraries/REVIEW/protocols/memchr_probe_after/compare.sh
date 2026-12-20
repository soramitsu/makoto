#!/bin/sh
# Review F5: the reviewer's probe (memchr before the bound, ../memchr_probe) and
# this probe (memchr with MAX_NEEDLE) run back to back, so both see the same load.
# Before: any needle length is admitted, so the worst case grows with the needle.
# After: the needle is at most 128 bytes, so the worst case is <= 128 x haystack.
D=$(dirname "$0")
B=$D/../memchr_probe/target/debug/memchr_review_probe
A=$D/target/debug/memchr_probe_after
uptime
for round in 1 2 3; do
  echo "round $round"
  echo "before:"; "$B" 1048576 128; "$B" 1048576 1024; "$B" 1048576 4096
  echo "after:";  "$A" 1048576 128; "$A" 4194304 128; "$A" 1048576 1024
done
uptime
