#!/bin/sh
# Compare renumbered helper bodies, lifetimes and named refusals. The
# fixtures are synthetic. With HELPER_ARCHIVE, HELPER_OLD_BASE and
# HELPER_NEW_BASE, read the pinned C model and Sail sources as well.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
work=$(mktemp -d)
# macOS sh can end early with status 0. Only a finished run may succeed.
finished=
trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -gt 0 ]; then bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
elif [ -n "${MAKOTO_DRIVER:-}" ]; then
    sh "$here/../../toolchain.sh" --ordinary "$MAKOTO_DRIVER" "$here" "$work/helper_bindings" >&2
    bin=$work/helper_bindings
else
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/helper_bindings
fi
cd "$work"
cp "$here"/fixtures/*.c .
count=0
accept() {
    expected=$1
    shift
    test "$("$bin" "$@")" = "$expected" || { echo "different answer: $*" >&2; exit 1; }
    count=$((count+1))
}
reject() {
    reason=$1
    shift
    rc=0
    "$bin" "$@" >out 2>err || rc=$?
    test "$rc" = 1
    test ! -s out
    test "$(cat err)" = "$reason" || { echo "different refusal: $(cat err)" >&2; exit 1; }
    count=$((count+1))
}

# Sail 0.19 removes the failure that no label can reach.
sed -e '/sail_match_failure/d' -e 's/zgaz35/zgaz3105/g' -e 's/finish_match_9/finish_match_19/g' condition.c >new
accept '{"finish_match_9":"finish_match_19","zgaz35":"zgaz3105"}' pair zConditionHolds condition.c new
accept '{}' pair zConditionHolds condition.c condition.c
sed 's/zghz37/zghz38/g' new >changed
accept '{"finish_match_9":"finish_match_19","zgaz35":"zgaz3105","zghz37":"zghz38"}' pair zConditionHolds condition.c changed
reject 'unselected helper' pair zOther condition.c condition.c
sed 's/zgaz36/zgaz3105/g' new >changed
reject 'captured name: invalid compiler observations' pair zConditionHolds condition.c changed
sed 's/zgaz3105/zcbz3105/g' new >changed
reject 'different generated name family: invalid compiler observations' pair zConditionHolds condition.c changed
sed 's/zPSTATE.zZ/zPSTATE.zN/' new >changed
reject 'different tokens: invalid compiler observations' pair zConditionHolds condition.c changed
sed 's/zcbz34 = zgaz36/zcbz34 = zgaz3105/' new >changed
reject 'inconsistent name: invalid compiler observations' pair zConditionHolds condition.c changed
sed 's/goto case_10;/goto case_5347;/' condition.c >changed
reject 'reachable failure label' pair zConditionHolds changed new
awk '/goto finish_match_9;/ && ++n == 2 { next } { print }' condition.c >changed
reject 'failure fall-through' pair zConditionHolds changed new

# Assertions move with their source lines and one conditional loses braces.
awk '/^    if \(zaligned\)/ { next } /else \{$/ && !done { sub(/else \{/,"else if (zaligned) {"); done=1 }
    /^    }$/ { next } { print }' memory.c | sed 's/5000/5015/g' >new
accept '{}' pair zMem_read__2 memory.c new
sed 's/5015/5016/g' new >changed
reject 'different tokens: invalid compiler observations' pair zMem_read__2 memory.c changed
sed 's/5000/3000/g' memory.c >changed
reject 'unmapped source location' pair zMem_read__2 changed memory.c

# The last extension test follows from the first seven.
sed -e 's/if ((zExtendType_UXTX != zexttype)) goto case_16652; //' -e '/sail_match_failure/d' extend.c >new
accept '{}' pair zExtendReg extend.c new
sed 's/SXTB/SXTX/' extend.c >changed
reject 'changed extension coverage' pair zExtendReg changed new
sed '/sail_match_failure/d' record.c >new
accept '{}' pair zBranchRecordAllowed record.c new
sed 's/zcbz31 = true;/goto end_cleanup_5;/' record.c >changed
reject 'reachable cleanup tail' pair zBranchRecordAllowed changed new

printf 'x' >new
printf 'unit zf(void) { { bool zgaz31; } return zgaz31; }' >changed
reject "out-of-scope name b'zgaz31'" pair zIsZero changed new
# Each parameter ends with a comma or a parenthesis, also near the start.
for text in 'unit zgaz31 { }' 'zf unit zgaz31 { bool }' 'lbits * zgaz31 { }' 'struct zk * zgaz31 { }' \
    'bool zgaz31 , { }' '{ unit zgaz31 , }'; do
    printf '%s' "$text" >changed
    reject "out-of-scope name b'zgaz31'" pair zIsZero changed changed
done
for text in 'unit zgaz31 ) { zgaz31 ; }' 'lbits * zgaz31 ) { zgaz31 ; }' 'struct zk * zgaz31 , { zgaz31 ; }' \
    '{ unit zgaz31 ; }' '{ enum zk zgaz31 = zgaz31 ; }'; do
    printf '%s' "$text" >changed
    accept '{}' pair zIsZero changed changed
done
printf 'unit zf(void) { return zgaz31(); }' >changed
reject 'generated field or callee' pair zIsZero changed new
printf 'unit zf(void) { __label__ case_1; }' >changed
reject 'unbalanced block or label set' pair zIsZero changed new
printf 'unit zf(void)' >changed
reject "b'{' is not in list" pair zIsZero changed new

# Scratch cells are created in order and released in the opposite order.
printf '[["zFirst",[190,250],["zghz31","zghz32","zghz33","zghz34"]],["zSecond",[332,376],[]]]' >request
accept '[[39,330],[332,376]]' regions request model.c
sed 's/,"zghz34"//' request >fewer
reject 'unbound or aliased static in zFirst' regions fewer model.c
sed '/  CREATE(sail_int)(&zghz32);/d' model.c >changed
printf '[["zFirst",[161,221],["zghz31","zghz32","zghz33","zghz34"]],["zSecond",[303,347],[]]]' >shifted
reject 'wrong lifetime for zFirst' regions shifted changed
sed -e 's/{  KILL(sail_int)(&zghz32);/{  KILL(lbits)(\&zghz31);/' -e 's/^  KILL(lbits)(&zghz31);/  KILL(sail_int)(\&zghz32);/' model.c >changed
reject 'wrong lifetime for zFirst' regions request changed
sed 's/^  startup_zOther();/   startup_zOther ();\
  startup_zOther();/' model.c >changed
reject 'indirect or conditional model hook' regions request changed
sed 's/  startup_zOther();/  startup_zFirst();/' model.c >changed
reject 'wrong model hook count' regions request changed
sed '/  create_letbind_72();/d' model.c >changed
reject 'missing MAX_VL hook' regions request changed
sed 's/  setup_rts();/  other();/' model.c >changed
reject 'unexpected init prefix' regions request changed
sed 's/  KILL(sail_int)(&zcount);/  other();/' model.c >changed
reject 'unexpected fini prefix' regions request changed

# Whole models have pinned identities.
reject 'different archived C model' qualify model.c model.c
reject 'different archived C model' locations model.c model.c model.c
reject 'wrong control input' controls model.c
reject 'invalid compiler observations' other
if [ -n "${HELPER_ARCHIVE:-}" ]; then
    accept '{"15":28,"39":2,"40":25}' locations "$HELPER_ARCHIVE" "${HELPER_OLD_BASE:?}" "${HELPER_NEW_BASE:?}"
    accept '{"rejected":["capture","width","predicate","call","line","jump","scope","generated call","hook","shutdown","nonlocal","reachable label","fall-through","extension coverage","conditional scope"],"synthetic":{"relocated_assertions":55,"renumbered":2694,"static_cells":932}}' \
        controls "$HELPER_ARCHIVE"
fi
echo "helper bindings: $count cases"
finished=yes
