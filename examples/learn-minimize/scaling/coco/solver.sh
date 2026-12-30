#!/bin/sh
# Build a self-contained shared library for the COCO hosts.
set -eu
if [ "$#" != 3 ]; then
    echo "usage: solver.sh SEED OUTPUT current|previous|STUDY" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../../.." && pwd -P)
seed=$1
output=$2
case $3 in
    current|previous) revision=6 ;;
    *) revision=$(sh "$here/../historical.sh" revision "$3") ;;
esac
if [ -e "$output" ] || [ -L "$output" ]; then
    echo "refusing to replace $output" >&2
    exit 1
fi
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-coco.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
modules='real point history line blocks regions schedule early later projection minimize'
grep -qx 'const REVISION: i64 = 6;' "$here/solver.mkt"
sed "s/^const REVISION: i64 = 6;$/const REVISION: i64 = $revision;/" "$here/solver.mkt" > "$tmp/main.mkt"
for name in $modules; do cp "$root/selfhost/learn/$name.mkt" "$tmp/"; done
if [ "$3" != current ]; then cp "$here/../regions/previous.mkt" "$tmp/regions.mkt"; fi
sh "$root/selfhost/maintainer/reference-input.sh" "$tmp/main.mkt" "$tmp/src" binary64 -- $modules > "$tmp/input"
"$seed" < "$tmp/input" > "$tmp/solver.c"

# The seed numbers functions by source position. Bind only the exact
# callback and solve signatures and reject a missing or ambiguous binding.
awk '
    /^m_u64 f_[0-9]+_coco_objective\(m_usize v_handle, m_words v_row\) \{$/ {
        objective=$2
        sub(/\(.*/, "", objective)
        sub(/ f_[0-9]+_coco_objective/, " unbound_coco_objective")
        callbacks++
    }
    /^m_i64 f_[0-9]+_coco_solve\(m_usize v_d, m_usize v_budget, m_bool v_grid, m_bool v_target, m_u64 v_ceiling, m_usize v_handle\) \{$/ {
        solve=$2
        sub(/\(.*/, "", solve)
        entries++
    }
    { print }
    END {
        if (callbacks != 1 || entries != 1) {
            print "unexpected Makoto callback ABI" > "/dev/stderr"
            exit 1
        }
        print "#define COCO_OBJECTIVE " objective
        print "#define COCO_SOLVE " solve
    }
' "$tmp/solver.c" > "$tmp/generated.c"

case $(uname -s) in Darwin) shared=-dynamiclib ;; *) shared=-shared ;; esac
"${CC:-cc}" -std=c11 -O2 -fPIC "$shared" -fvisibility=hidden -fwrapv -fno-strict-aliasing \
    -Werror=return-type -Werror=incompatible-pointer-types -I "$tmp" "$here/solver.c" -o "$output"
