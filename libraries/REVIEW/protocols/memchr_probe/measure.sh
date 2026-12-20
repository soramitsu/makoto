#!/bin/sh
# Worst case of memchr::find / rfind (no match, every offset compares the whole needle).
# Measured 2026-12-18 on the loaded Mac (load ~370 on 20 CPUs):
#   65536 x 64: 2-3 ms; 262144 x 256: 664/740 ms; 1 MiB x 1 KiB: 19.3/16.8 s; 1 MiB x 4 KiB: 61.6/64.3 s
P=$(dirname "$0")/target/debug/memchr_review_probe
"$P" 65536 64
"$P" 262144 256
"$P" 1048576 1024
"$P" 1048576 4096
