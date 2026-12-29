#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/heap_sources
else
    bin=$1
fi
accept() {
    printf '%s' "$2" >"$dir/in"
    printf '%s' "$3" >"$dir/out"
    "$bin" "$1" "$dir/in" >"$dir/got"
    cmp "$dir/got" "$dir/out"
}
reject() {
    printf '%s' "$2" >"$dir/in"
    rc=0
    "$bin" "$1" "$dir/in" >"$dir/got" 2>"$dir/error" || rc=$?
    test "$rc" = 1
    test ! -s "$dir/got"
    test "$(cat "$dir/error")" = "$3"
}
accept vector '(&((&x)->a))->data[2]' \
    '(&((&x)->a))->data[sail_heap_index((&((&x)->a))->data,(&((&x)->a))->len,sizeof(*(&((&x)->a))->data),2)]'
accept vector '(rop->data) + n' '(&rop->data[sail_heap_index(rop->data,rop->len,sizeof(*rop->data),n)])'
accept vector 'op.data[i] = v.b.data[j];' \
    'op.data[sail_heap_index(op.data,op.len,sizeof(*op.data),i)] = v.b.data[sail_heap_index(v.b.data,v.b.len,sizeof(*v.b.data),j)];'
ptr='  rop->data = sail_new_array(struct T, rop->len);'
accept vector "$ptr" "$ptr"
reject vector 'x.data[i++]' 'unsupported vector pointer use'
reject vector 'f(v.b.data[i], op.data)' 'uncovered vector index'
reject vector 'v.data[i] = other->data[j];' 'uncovered vector index'
reject model changed 'different generated model'
reject header changed 'different generated model'

accept runtime 'mpz_init(*x.bits); mpz_init_set_ui(*p->bits, 1); f(*p->bits); *x.bits_2;' \
    '#include "sail_heap.h"
mpz_init(*((mpz_t *)sail_heap_bits(x.bits, 1))); mpz_init_set_ui(*((mpz_t *)sail_heap_bits(p->bits, 1)), 1); f(*((mpz_t *)sail_heap_bits(p->bits, 0))); *x.bits_2;'
start='mpz_t addr_bv; mpz_set_ui(addr_bv, addr.bits);'
stop='mpz_clear(addr_bv);'
reject runtime "$start $stop" 'unknown borrowed headers'
reject runtime "$start $stop $start" 'unknown borrowed headers'
borrow="$start
    sail_heap_stack(&addr_bv); $stop
    sail_heap_stack(NULL);"
accept runtime "$start $stop $start $stop" "#include \"sail_heap.h\"
$borrow $borrow"
reject arithmetic '*x.bits' 'different long bit accesses'
reject system '*x.bits' 'different long bit accesses'
eight='*x.bits *a.bits *b.bits *c.bits *d.bits *e.bits *f.bits *g.bits'
printf '%s' "$eight" >"$dir/in"
"$bin" system "$dir/in" >"$dir/got"
many=''
for _ in 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20; do many="$many $eight"; done
reject arithmetic "$many" 'different Sail arithmetic runtime'
if [ -n "${MAKOTO_HEAP_MODEL:-}" ]; then
    "$bin" model "$MAKOTO_HEAP_MODEL" >"$dir/model"
    "$bin" header "$MAKOTO_HEAP_MODEL" >"$dir/header"
fi
if [ -n "${MAKOTO_SAIL_RUNTIME:-}" ]; then
    "$bin" arithmetic "$MAKOTO_SAIL_RUNTIME/sail.c" >"$dir/sail"
    "$bin" system "$MAKOTO_SAIL_RUNTIME/rts.c" >"$dir/rts"
fi
echo "Checked Sail vector access, borrowed headers and pinned input refusals."
