#!/bin/sh
# Print a changed copy of a module of toolchain/interp for the frame controls.
#   interp_change.sh passes   INT_EXEC   call frame_rows::before at every pass
#   interp_change.sh missing  INT_STATE  a copy and a shared loan add no holder
#   interp_change.sh separate INT_STATE  they copy the array into a new block
#   interp_change.sh inplace  INT_HEAP   a write ignores the other holders
# Every place that is changed must occur exactly once.
set -eu
[ "$#" = 2 ] || { echo "usage: interp_change.sh passes|missing|separate|inplace MODULE" >&2; exit 2; }
case $1 in
    passes) awk '
        $0 == "        let w = x.b.words[x.pc];" { print "        frame_rows::before(&x,&p);"; found++ }
        { print }
        END { exit found != 1 }' "$2" ;;
    missing|separate) awk -v how="$1" '
        BEGIN {
            retain = "int_heap::retain(&mut x.h,v);"
            change = how == "separate" ? "if elements(&x,v) != 0 { return separate(&mut x,v); } " retain : ""
        }
        /^pub fn operand\(/ || /^pub fn read_place\(/ { inside = 1; count = 0 }
        inside {
            at = index($0,retain)
            if (at) { count++; $0 = substr($0,1,at-1) change substr($0,at+length(retain)) }
        }
        { print }
        /^}/ { if (inside && count != 1) bad = 1; found += inside; inside = 0 }
        END {
            if (how == "separate") {
                print ""
                print "fn elements(x: &Exec, v: V) -> usize {"
                print "    if v.t & 31 == int_heap::ARRAY && v.d != 0 { int_heap::len(&x.h,v.d) } else { 0 }"
                print "}"
                print "fn separate(x: &mut Exec, v: V) -> V uses alloc {"
                print "    let n = elements(&x,v);"
                print "    V { t: v.t, d: int_heap::slice(&mut x.h,v.d,0,n,0) }"
                print "}"
            }
            exit bad || found != 2
        }' "$2" ;;
    inplace) awk '
        /^pub fn own\(/ { inside = 1 }
        inside && $0 == "    if !view && (v.d == 0 || h.cells[v.d as usize] == 1) { return v; }" {
            sub(/== 1\) \{/,">= 1) {"); found++ }
        { print }
        /^}/ { inside = 0 }
        END { exit found != 1 }' "$2" ;;
    *) echo "interp_change.sh: unknown change $1" >&2; exit 2 ;;
esac || { echo "interp_change.sh: $2 is not in the form that this control knows" >&2; exit 1; }
