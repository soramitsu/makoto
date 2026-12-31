#!/bin/sh
# Exercise both bindings with the same independently specified rows.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
if [ -d "$here/../archives" ]; then here=$(CDPATH='' cd "$here/../archives/coco" && pwd -P); fi
seed=${MAKOTO_SEED:-$here/../../../../target/toolchain/makoto-seed}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-abi.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
"$seed" < "$here/abi.mkt" > "$tmp/abi.c"
awk '
    /^m_usize f_[0-9]+_invoke\(m_usize v_d, m_usize v_budget, m_usize v_test, m_mut v_counts\) \{$/ {
        call=$2; sub(/\(.*/, "", call)
        sub(/ f_[0-9]+_invoke/, " unbound_invoke")
        calls++
    }
    /^m_u64 f_[0-9]+_objective\(m_bool v_grid, m_usize v_test, m_usize v_call, m_words v_row\) \{$/ {
        check_row=$2; sub(/\(.*/, "", check_row)
        rows++
    }
    { print }
    END {
        if (calls != 1 || rows != 1) exit 1
        print "#define INVOKE " call
        print "#define CHECK_ROW " check_row
    }
' "$tmp/abi.c" > "$tmp/abi-generated.c" || { echo "unexpected callback test ABI" >&2; exit 1; }
for abi in grid box; do
    sh "$here/solver.sh" "$seed" "$tmp/$abi.so" previous "$abi"
    if [ "$abi" = grid ]; then
        entry=search
        grid=1
        # The binding host chooses the grid path by symbol absence.
        case $(uname -s) in
            Darwin) nm -gU "$tmp/grid.so" ;;
            *) nm -D --defined-only "$tmp/grid.so" ;;
        esac > "$tmp/symbols"
        grep -Eq ' _?search$' "$tmp/symbols"
        if grep -Eq ' _?(search_box|stop_at)$' "$tmp/symbols"; then exit 1; fi
    else
        entry=search_box
        grid=0
    fi
    "${CC:-cc}" -std=c11 -O2 -fwrapv -fno-strict-aliasing -I "$tmp" -DENTRY=$entry -DGRID=$grid \
        "$here/abi.c" "$tmp/$abi.so" -o "$tmp/check"
    "$tmp/check"
    echo "$abi callback rows, signed Q48 limits and call counts passed"
done
