#!/bin/sh
# Exercise the complete checkout module separately from its older proof
# fixture. Both locked builds must run, including every checked example.
set -eu
driver=$1
pkg=$2
work=$3
expected=$4
"$driver" lock "$pkg" > "$work/current.lock"
for mode in build-locked build-checked-locked; do
    "$driver" "$mode" "$pkg" "$work/current.lock" > "$work/current.c"
    if test "$mode" = build-checked-locked; then
        test "$(grep -c '^m_bool admitted=1;' "$work/current.c")" = "$expected"
    fi
    "${CC:-cc}" -std=c11 -O0 -Werror=return-type -DMAKOTO_TEST -DMAKOTO_REQUIRE_ALL_EXAMPLES \
        "$work/current.c" -o "$work/current"
    "$work/current" </dev/null
done
echo "Both locked builds passed for the current module with $expected linked examples."
