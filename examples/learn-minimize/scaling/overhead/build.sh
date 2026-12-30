#!/bin/sh
# The two Makoto compilations have independent search states and axis caches.
# Bind only the checked slot signatures. The single-unit control sends all
# three modules through one link-time code generation pass.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
learn=$root/selfhost/learn
# Emit revision, diagnostic and COCO policy. A diagnostic is a distinct
# build of a particular policy. Only the nominal policy supplies costs.
profile() {
    name=$1
    control=NORMAL
    case $name in
        # The earliest studies share Continuation's ten 256-call cost
        # streams. These slots implement only the timed Q48 prefix.
        blended) printf '%s\n' '-14 NORMAL continuation'; return ;;
        retraced) printf '%s\n' '-13 NORMAL continuation'; return ;;
        wide) printf '%s\n' '-12 NORMAL continuation'; return ;;
        fourlate-search) control=SEARCH ;;
        fourlate-table) control=TABLE ;;
        fourlate-cache) control=CACHE ;;
        crossing-initial) control=INITIAL ;;
        reconsider-flat) control=FLAT ;;
        range14-copy) control=COPY ;;
        range14-no-groups) control=GENERAL ;;
        range14-policy-only) control=BOTH ;;
        horizon5-chains) control=CHAINS ;;
        horizon5-quarter) control=QUARTER ;;
        horizon5-uncapped) control=UNCAPPED ;;
        trough7-policy) control=WIDE ;;
        bend8-policy) control=PRIOR_MASK ;;
        bend8-eight) control=EIGHT ;;
        bend8-four) control=FOUR ;;
        bend8-move) name=trough7; control=MOVE ;;
        ridge6-policy) control=EAGER ;;
        ridge6-axes) control=AXES ;;
    esac
    if [ "$control" != NORMAL ]; then name=${name%%-*}; fi
    revision=$(sh "$here/historical.sh" revision "$name")
    nominal=$(policy "$revision")
    if [ "$control" = TABLE ]; then nominal=ninth; fi
    printf '%s %s %s\n' "$revision" "$control" "$nominal"
}

policy() {
    case $1 in
        -14) echo blended; return ;;
        -13) echo retraced; return ;;
        -12) echo wide; return ;;
    esac
    name=$(awk -v r="$1" '$2==r+13 && $2>=2 && $2<=19 {print $1}' "$here/studies/cohorts.txt")
    [ -n "$name" ] || exit 2
    [ "$(sh "$here/historical.sh" revision "$name")" = "$1" ] || exit 2
    printf '%s\n' "$name"
}

case ${1:-} in
    profile) [ "$#" = 2 ] || exit 2; profile "$2"; exit ;;
    name) [ "$#" = 2 ] || exit 2; policy "$2"; exit ;;
esac

[ "$#" = 5 ] || { echo 'usage: build.sh SEED EMPTY_DIR LEFT RIGHT SINGLE_UNIT' >&2; exit 2; }
seed=$1
tmp=$2
left=$3
right=$4
flags='-std=c11 -O2 -fwrapv -fno-strict-aliasing -Werror=return-type -Werror=incompatible-pointer-types'
case $5 in 0) ;; 1) flags="$flags -flto" ;; *) exit 2 ;; esac
if [ "${SANITIZE:-0}" = 1 ]; then flags="$flags -fsanitize=address,undefined -fno-sanitize-recover=all"; fi
mkdir "$tmp"
modules='real point history line blocks regions schedule early later projection index minimize'
for name in $modules; do
    case $name in
        index) cp "$here/overhead/index.mkt" "$tmp/" ;;
        regions) cp "$here/regions/previous.mkt" "$tmp/regions.mkt" ;;
        minimize)
            sed -e 's/history::insert(/index::insert(/g' \
                -e '/if candidate/s/index::insert(\&points, \&mut m.slots, \&out) {/index::accept(\&points, \&mut m.slots, \&out, m.projection.has_key, m.projection.key, m.projection.fitted) {/' \
                "$learn/minimize.mkt" > "$tmp/minimize.mkt"
            cat "$here/overhead/search.mkt" >> "$tmp/minimize.mkt" ;;
        projection)
            sed 's/history::contains(/index::contains(/g' "$learn/projection.mkt" > "$tmp/projection.mkt" ;;
        *) cp "$learn/$name.mkt" "$tmp/" ;;
    esac
done
sh "$here/overhead/columns.sh" "$seed" "$tmp"
modules="$modules prefix"
# Keep these checks coupled to the current solver. A new lookup site must
# use the same table as insertion and the first choice alone has a saved key.
grep -q 'index::contains(' "$tmp/projection.mkt"
[ "$(grep -c 'index::accept(' "$tmp/minimize.mkt")" = 1 ]
[ "$(grep -c 'index::insert(' "$tmp/minimize.mkt")" = 2 ]

signature='(m_usize v_d, m_usize v_budget, m_usize v_shift, m_words v_costs, m_mut v_cache, m_mut v_trace)'
build_slot() (
    side=$1
    if [ "$2" = reference ]; then
        resolution='-11 REFERENCE continuation'
    else
        resolution=$(profile "$2")
    fi
    set -- $resolution
    sed -e 's/^mod minimize;$/mod minimize; mod prefix;/' \
        -e "s/^const REVISION: i64 = 6;$/const REVISION: i64 = $1;/" \
        -e "s/^fn variant() -> usize { NORMAL }$/fn variant() -> usize { $2 }/" \
        "$here/overhead/slot.mkt" > "$tmp/main.mkt"
    grep -Fqx "const REVISION: i64 = $1;" "$tmp/main.mkt"
    grep -Fqx "fn variant() -> usize { $2 }" "$tmp/main.mkt"
    sh "$root/selfhost/maintainer/reference-input.sh" "$tmp/main.mkt" "$tmp/$side-src" binary64 -- $modules > "$tmp/$side.input"
    "$seed" < "$tmp/$side.input" > "$tmp/$side.c"
    # Private copies of generated symbols keep code layout independent.
    sed -E "s/f_[0-9]+_run_slot/bench_${side}/g; s/f_([0-9]+)_/${side}_f_\\1_/g; s/f_main/${side}_entry/g; s/mk_zmag_/${side}_zmag_/g" \
        "$tmp/$side.c" > "$tmp/$side-bound.c"
    [ "$(grep -Fxc "m_bool bench_$side$signature {" "$tmp/$side-bound.c")" = 1 ]
    "${CC:-cc}" $flags -Dmain=${side}_main -Dmk_main=${side}_mk_main \
        -c "$tmp/$side-bound.c" -o "$tmp/$side.o"
)
build_slot left "$left"
build_slot right "$right"
"$seed" < "$here/overhead/measure.mkt" > "$tmp/measure.c"
sed -E 's/f_[0-9]+_run_(left|right)/bench_\1/g' "$tmp/measure.c" > "$tmp/driver.c"
awk -v sig="$signature" '
    $0 == "m_bool bench_left" sig " {" { left++; skip=1; next }
    $0 == "m_bool bench_right" sig " {" { right++; skip=1; next }
    skip && /^}/ { skip=0; next }
    !skip { print }
    END { if (skip || left != 1 || right != 1) exit 1 }
' "$tmp/driver.c" > "$tmp/bound.c" || { echo 'unexpected timing ABI' >&2; exit 1; }
"${CC:-cc}" $flags "$tmp/bound.c" "$tmp/left.o" "$tmp/right.o" -o "$tmp/measure"
