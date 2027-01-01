#!/bin/sh
# Check that the tests for Linux notice errors. Each line of mutations.txt
# is NAME|FILE|OLD|NEW|CHECK|MESSAGE. It changes one place in a copy of the
# backend, and CHECK has to fail with MESSAGE, a regular expression that
# may contain |.
#   sh mutations.sh SEED TOOLS SYSROOT WORK [NAMES]
# TOOLS has arm64 and same. JOBS limits the parallel cases, 3 by default.
# NAMES is a regular expression for the names of the cases.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
arm64=$here/../../arm64
seed=$1 tools=$2 sysroot=$3 work=$4 chosen=${5:-.}
if [ "${ONE:-}" ]; then
    IFS='|' read -r name file old new check message <<ROW
$(awk -v name="$ONE" -F '|' '$1 == name' "$here/mutations.txt")
ROW
    dir=$work/$name
    rm -rf "$dir"
    mkdir -p "$dir/source"
    cp "$arm64"/*.mkt "$dir/source"
    awk -v old="$old" -v new="$new" '{
            at = index($0, old)
            if (at) { n++; $0 = substr($0, 1, at - 1) new substr($0, at + length(old)) }
            print
        }
        END { exit n != 1 }' "$arm64/$file.mkt" > "$dir/source/$file.mkt" || { echo "$name: the text to change is not in $file.mkt once"; exit 1; }
    TARGET=linux SOURCE=$dir/source OPTIMIZE=-O0 sh "$arm64/build.sh" tool "$seed" "$dir/linux" || { echo "$name: the changed backend does not build"; exit 1; }
    status=0
    case $check in
        objects) sh "$here/objects.sh" "$tools/arm64" "$dir/linux" "$tools/same" "$sysroot" "$dir/check" ;;
        guard) sh "$here/guard.sh" "$dir/linux" "$sysroot" "$dir/check" ;;
    esac > "$dir/log" 2>&1 || status=$?
    [ "$status" -ne 0 ] || { echo "$name: the check $check did not notice"; exit 1; }
    grep -qE "$message" "$dir/log" || { echo "$name: the check $check failed in another way: $(head -3 "$dir/log" | tr '\n' ' ')"; exit 1; }
    echo "noticed $name: $(grep -m 1 -E "$message" "$dir/log" | cut -c1-100)"
    rm -rf "$dir/check" "$dir/source" "$dir/linux"
    exit
fi
mkdir -p "$work"
awk -F '|' -v chosen="$chosen" 'NF >= 6 && $1 ~ chosen { print $1 }' "$here/mutations.txt" > "$work/list"
xargs -P "${JOBS:-3}" -I NAME env ONE=NAME sh "$here/mutations.sh" "$seed" "$tools" "$sysroot" "$work" < "$work/list" || exit 1
echo "$(wc -l < "$work/list" | tr -d ' ') changes to the backend for Linux are noticed"
