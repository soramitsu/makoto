#!/bin/sh
# Write lref_harness.mkt from the three C texts beside it. They are parts of
# the programs that a native selection builds, and only Clang reads them.
#   harness.sh > lref_harness.mkt
set -eu
export LC_ALL=C
cd "$(dirname "$0")"
cat <<'X'
// Written by harness.sh from harness_*.c and harness_count.h. Change those
// files and run it again.
//
// Interface
//   put_calls(out)      append a `main` that times every call by itself
//   put_header(out)     append the counting of storage and output, which
//                       comes before the program
//   put_count(out)      append a `main` that prints those counts
use cert_text::put;
X
part() {
    printf '\npub fn put_%s(out: &mut Vec<u8>) uses alloc {\n' "$1"
    awk '{ gsub(/\\/, "\\\\"); gsub(/"/, "\\\""); print "    put(&mut out,b\"" $0 "\\n\");" } END { print "}" }' "$2"
}
part calls harness_calls.c
part header harness_count.h
part count harness_count.c
