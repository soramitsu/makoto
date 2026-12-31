#!/bin/sh
# Build a self-contained shared library for the COCO hosts.
set -eu
if [ "$#" -lt 3 ] || [ "$#" -gt 4 ]; then
    echo "usage: solver.sh SEED OUTPUT current|previous|STUDY [box|grid]" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
if [ -d "$here/../archives" ]; then here=$(CDPATH='' cd "$here/../archives/coco" && pwd -P); fi
root=$(CDPATH='' cd "$here/../../../.." && pwd -P)
seed=$1
output=$2
policy=$3
if [ "$policy" -ef "$here/../regions/previous.mkt" ]; then policy=previous; fi
if [ "$policy" -ef "$root/crates/makoto-learn/src" ]; then policy=current; fi
pilot=0
case $policy in
    stalls-broad|plateau-broad|turns-broad|recall-broad|rebound-broad|rescue-broad|sweep-broad|twins-broad|ninth-broad|fourlate-broad|reconsider-broad)
        pilot=schedule::BROAD ;;
    twins-early|ninth-early|fourlate-early) pilot=schedule::EARLY ;;
    turns-first) pilot=schedule::TURNS_FIRST ;;
    turns-delayed) pilot=schedule::TURNS_DELAYED ;;
    rescue-cluster) pilot=schedule::RESCUE_CLUSTER ;;
    rescue-stride) pilot=schedule::RESCUE_STRIDE ;;
    ninth-threshold) pilot=schedule::NINTH_THRESHOLD ;;
    crossing-long) pilot=schedule::CROSSING_LONG ;;
    crossing-loose) pilot=schedule::CROSSING_LOOSE ;;
    reconsider-retry) pilot=schedule::RECONSIDER_RETRY ;;
    trough7-pilot) pilot=schedule::TROUGH_PILOT ;;
    review-screening) pilot=schedule::SCREENING ;;
    wide-unconditional) pilot=schedule::UNCONDITIONAL ;;
esac
if [ "$pilot" != 0 ]; then policy=${policy%%-*}; fi
case $policy in
    current|previous) revision=6 ;;
    *) revision=$(sh "$here/../historical.sh" revision "$policy") ;;
esac
case ${4-box} in
    box) set -- ;;
    grid) set -- -DCOCO_GRID_ONLY ;;
    *) echo "expected box or grid callback" >&2; exit 2 ;;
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
sed -e "s/^const REVISION: i64 = 6;$/const REVISION: i64 = $revision;/" \
    -e "s/^fn pilot() -> usize { 0 }$/fn pilot() -> usize { $pilot }/" \
    "$here/solver.mkt" > "$tmp/main.mkt"
grep -Fqx "fn pilot() -> usize { $pilot }" "$tmp/main.mkt"
for name in $modules; do cp "$root/toolchain/learn/$name.mkt" "$tmp/"; done
if [ "$policy" != current ]; then cp "$here/../regions/previous.mkt" "$tmp/regions.mkt"; fi
sh "$root/toolchain/maintainer/reference-input.sh" "$tmp/main.mkt" "$tmp/src" binary64 -- $modules > "$tmp/input"
if [ -n "${COCO_BUILD_LABEL:-}" ]; then
    for file in "$tmp/input" "$here/solver.c"; do
        digest=$(shasum -a 256 < "$file")
        printf '%s %s SHA-256 %s\n' "$COCO_BUILD_LABEL" "${file##*/}" "${digest%% *}" >&2
    done
fi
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
    -Werror=return-type -Werror=incompatible-pointer-types "$@" -I "$tmp" "$here/solver.c" -o "$output"
