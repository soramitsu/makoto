#!/usr/bin/env bash
# Small fixtures for source preservation and short-circuit placement.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/condition-capture.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z ${CONDITION_CAPTURE:-} ]]; then
    cp -R "$here/"{Kamotsu.toml,src} "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build
    CONDITION_CAPTURE=$work/target/debug/condition_capture
fi
cd "$work"
reject() {
    local rc=0
    "$CONDITION_CAPTURE" "$@" > out 2> err || rc=$?
    test "$rc" -eq 1
    test ! -s out
}

cat > program <<'C'
#include "local_guard_observe.c"
static mk_e9 mk_fn28(mk_vec_mk_s6 *restrict v0, mk_s6 v1) {
    if (((*v0)).len >= ((*v0)).cap) mk_intrinsic_fault();
}
static mk_vec_uint8_t mk_fn31(mk_vec_mk_s6 *restrict v0, uint64_t v1, mk_vec_uint8_t v2) {
    v5 = ((v1) < ((*v0)).len ? (v1) : (v1) % (((*v0)).len + (((*v0)).len == 0)));
}
static mk_s6 mk_fn32(mk_vec_mk_s6 *restrict v0, uint64_t v1) {
    if (at >= ((*v0)).len) mk_intrinsic_fault();
}
static void mk_drop_mk_vec_uint8_t(mk_vec_uint8_t *x) {
    if (x->cap) mk_heap_free(x->ptr, x->cap * sizeof(uint8_t), _Alignof(uint8_t));
}
C
"$CONDITION_CAPTURE" program program > instrumented
test "$(grep -c 'local_limit(' instrumented)" -eq 4
test "$("$CONDITION_CAPTURE" source-edits program)" -eq 8
reject program instrumented
sed 's/at >=/at >/' program > changed
reject program changed

cat > caller <<'C'
int main(void) {
    if (k.len == key.f0.len && (!k.len || !lookup_compare(k.ptr, key.f0.ptr, k.len))) break;
}
C
"$CONDITION_CAPTURE" caller caller > original
"$CONDITION_CAPTURE" repeat caller > repeated
test "$(grep -o 'lookup_predicate(at, 2,' original | wc -l)" -eq 1
test "$(grep -o 'lookup_predicate(at, 2,' repeated | wc -l)" -eq 2
reject caller original
sed 's/||/\&\&/' caller > changed
reject repeat changed

printf 'K 1 0 0 1 2 1 1 97\nP 1 0 0 1 1 1 1\nP 1 0 0 2 1 1 0\nC 1 0 2 3 1 2\nP 1 0 0 3 1 1 1\n' > lookup
printf '%s' '["K 1 0 0 1 2 1 1 97\nC 1 0 2 3 1 2\n",[[1,1,0,0,1,1,1,1],[1,1,0,0,2,1,1,0],[2,1,0,0,3,1,1,1]]]' > expected
"$CONDITION_CAPTURE" predicates lookup > actual
cmp expected actual
for row in 'P 01 0 0 1 1 1 1' 'P 36 0 0 1 1 1 1' 'P 1 0 0 1 1 1 2'; do
    printf '%s\n' "$row" > changed
    reject predicates changed
done
echo 'Checked four bounds probes, eight duplicate statements and short-circuit positions'
