# A reservation in bytes that the process allocator cannot hold is refused
# before the allocator is asked, and so does not use up a failure that is
# meant for the next real allocation. BYTES is 2^62, and each count is the
# largest that fits, or one more. The strides are those of the C types, not
# of this compiler.
. "$here/lib.sh"
cases='u8:1 u16:2 u64:8 u128:16 [u32;0]:1 [u8;3]:3 Option<u64>:16 Option<Box<u8>>:8 Option<Shared<u8>>:8
    Option<Option<Box<u8>>>:16 Vec<u8>:24 Padded:24 Wide:48 Tag:4 Payload:32 Entry:48 Node:16 Count:4 Atomic<u64>:8 Mutex<u64>:16'
bytes62=4611686018427387904
language=0.2.0 profile=makoto-linear/4
text() { # EXTRA
    printf '%s\n' 'type Count = u32 where self > 0;
struct Padded { a: u8, b: u64, c: u8 }
struct Wide { a: u8, b: u128, c: u8 }
enum Tag { Left, Right }
enum Payload { Empty, Pair(u8, u64), Many([u8; 17]) }
struct Entry { key: Vec<u8>, value: Vec<u8> }
struct Node { rest: Option<Box<Node>>, n: u32 }

fn main() -> u8 uses io, alloc {'
    i=0
    for case in $cases; do
        printf '    let mut v%s: Vec<%s> = vec_new();\n    let ok%s = vec_try_reserve(&mut v%s, %s);\n    print_bool(ok%s);\n    print_uint(vec_capacity(&v%s) as u64);\n    println();\n' \
            $i "${case%:*}" $i $i $((bytes62 / ${case##*:} + $1)) $i $i
        i=$((i+1))
    done
    printf '%s\n' '    let mut small: Vec<u8> = vec_new();
    let last = vec_try_reserve(&mut small, 1);
    print_bool(last);
    print_uint(vec_capacity(&small) as u64);
    println();
    0
}'
}
# What the program has to print.
expected() { # GRANTED SMALL
    for case in $cases; do
        if [ "$1" = yes ]; then echo "true$((bytes62 / ${case##*:}))"; else echo false0; fi
    done
    if [ "$2" = yes ]; then echo true1; else echo false0; fi
}
for extra in 0 1; do
    package fits$extra reserve -
    printf '\n[capabilities]\nalloc = true\nio = true\n' >> fits$extra/Kamotsu.toml
    text $extra > fits$extra/src/main.mkt
done

note 'One element too many: the only attempt is that of the small reservation'
json --package fits1 run
expected no yes > want
must cmp "$log/$step.out" want
json --package fits1 run --alloc-fail-at 1
expected no no > want
must cmp "$log/$step.out" want
note 'The largest count: every reservation is an attempt'
json --package fits0 run
expected yes yes > want
must cmp "$log/$step.out" want
json --package fits0 run --alloc-fail-at 21
expected yes no > want
must cmp "$log/$step.out" want
json --package fits0 run --alloc-fail-at 22
expected yes yes > want
must cmp "$log/$step.out" want

# The same in C, with an allocator that takes the request sizes down. It
# refuses each of them but the last, which is one byte.
sizes=
for case in $cases; do sizes="$sizes UINT64_C($((bytes62 / ${case##*:} * ${case##*:}))),"; done
cat > probe.c <<'END'
#include <stdint.h>
#include <stdlib.h>
static const uint64_t expected[] = { SIZES 1 };
static size_t attempts;
static int fail_small;
static void *probe(size_t n, size_t size) {
    if (n != 1 || attempts >= sizeof expected / sizeof expected[0] ||
        size != expected[attempts++]) exit(2);
    if (size != 1 || fail_small) return NULL;
    return calloc(1, 1);
}
#define calloc probe
#define main reserve_main
#include "reserve.c"
#undef main
#undef calloc
int main(int argc, char **argv) {
    (void)argv;
    fail_small = argc > 1;
    int status = reserve_main();
    return attempts == sizeof expected / sizeof expected[0] ? status : 3;
}
END
for extra in 0 1; do
    for mode in '' --release; do
        # shellcheck disable=SC2086
        "$makotoc" emit-c $mode fits$extra > reserve.c 2> said || { cat said >&2; exit 1; }
        if [ $extra = 0 ]; then list=$sizes; else list=; fi
        must cc -std=c11 -O2 -DSIZES="$list" probe.c -o probe
        for small in yes no; do
            status=0
            if [ $small = yes ]; then ./probe > got 2> said || status=$?; else ./probe fail > got 2> said || status=$?; fi
            expected no $small > want
            must test "$status" = 0
            must test ! -s said
            must cmp got want
            note "C${mode:+ $mode} with a count of $extra more and the last one ${small}: as expected"
        done
    done
done
