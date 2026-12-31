#!/bin/sh
# The C compiler of a control run, named by CC. In the C of the observer it
# gives goal_places::planted and goal_places::reached their working bodies:
# `planted` marks its place and says whether GOAL_DEFECT has its number, and
# `reached` says whether a place was marked since the last call. The Makoto
# language has no such mutable state. Everything else goes to the compiler
# named by GOAL_CC unchanged.
set -eu
marks() {
    cat <<'TEXT'
#include <stdlib.h>
static unsigned char goal_marks[64];
static int goal_planted(unsigned long long number) {
    static long active = -1;
    if (active < 0) { const char *text = getenv("GOAL_DEFECT"); active = text ? atol(text) : 0; }
    if (number >= sizeof goal_marks) abort();
    goal_marks[number] = 1;
    return active == (long)number;
}
static int goal_reached(unsigned long long number) {
    if (number >= sizeof goal_marks) abort();
    int was = goal_marks[number];
    goal_marks[number] = 0;
    return was;
}
TEXT
}
source=''
for arg in "$@"; do
    case $arg in *.c) [ -z "$source" ] || exit 2; source=$arg ;; esac
done
[ -n "$source" ] || exit 2
{
    marks
    # A definition with another signature, or none, is an error.
    awk '
        /^m_bool f_[0-9]+_(planted|reached)\(m_u64 v_number\) \{$/ {
            name = $0; sub(/^m_bool f_[0-9]+_/, "", name); sub(/\(.*/, "", name)
            count[name]++
            print
            print "return goal_" name "(v_number);"
            next
        }
        { print }
        END { exit !(count["planted"] == 1 && count["reached"] == 1) }' "$source"
} >"$source.marked"
mv "$source.marked" "$source"
exec "${GOAL_CC:-cc}" "$@"
