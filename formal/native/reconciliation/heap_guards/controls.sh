#!/bin/sh
# Ask the replay for its own independent diagnostic for each proposed edit.
set -eu
guard=$1 dir=$2
if [ "${3:-transient}" = prefix ]; then
    "$guard" prefix-plan "$dir/transient.bin" >"$dir/plan"
    "$guard" prefix-attendance "$dir/stats" "$dir/compression" >"$dir/replies"
    set -- prefix-trial "$dir" "$4"
    check=prefix-check
    data=$dir/HeapPrefixData.lean
else
    "$guard" single-plan "$dir/transient.bin" >"$dir/plan"
    "$guard" attendance "$dir/stats" >"$dir/replies"
    set -- trial "$dir"
    check=single-check
    data=$dir/HeapTransientData.lean
fi
while IFS= read -r edit; do
    rc=0
    "$guard" "$@" "$edit" >"$dir/accepted" 2>"$dir/diagnostic" || rc=$?
    test "$rc" -eq 1
    test ! -s "$dir/accepted"
    test -s "$dir/diagnostic"
    printf '\n%s' "$(cat "$dir/diagnostic")" >>"$dir/replies"
done <"$dir/plan"
"$guard" "$check" "$dir/replies" "$data"
