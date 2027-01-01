#!/bin/sh
# Write lbench_runner.mkt from runner.c. The C text is a part of the programs
# that a native selection builds, and only Clang reads it.
#   runner.sh > lbench_runner.mkt
set -eu
export LC_ALL=C
cd "$(dirname "$0")"
echo '// Written by runner.sh from runner.c. Change that file and run it again.'
echo '//'
echo '// Interface'
echo '//   put_runner(out)     append the C text that times both sides'
echo 'use cert_text::put;'
echo
# A function keeps the line count that the compiler handles well.
awk '
    BEGIN { part = 0; size = 64 }
    {
        if (size == 64) {
            if (part > 0) print "}\n"
            part++
            size = 0
            print "fn part" part "(out: &mut Vec<u8>) uses alloc {"
        }
        size++
        gsub(/\\/, "\\\\")
        gsub(/"/, "\\\"")
        print "    put(&mut out,b\"" $0 "\\n\");"
    }
    END {
        print "}\n"
        print "pub fn put_runner(out: &mut Vec<u8>) uses alloc {"
        for (i = 1; i <= part; i++) print "    part" i "(&mut out);"
        print "}"
    }' runner.c
