# The C interface of a package that uses only what language 0.1 has
# (kotowari/09 section 7 item 11, kotowari/05 section 11.9). The headers have
# the bytes that the toolchain of language 0.1 wrote, golden/NAME.h, and both
# libraries link into one program with declarations written by hand. Their
# package names differ only in - and _.
. "$here/lib.sh"
x1=$fixtures/services_x1
kamotsu=$tool tool=$makotoc
for name in a-b a_b; do
    copy "$x1/$name" $name
    run emit-c --header $name
    must cmp "$log/$step.out" "$x1/golden/$name.h"
    note 'the header of language 0.1'
    run emit-c --release --library $name
    must cp "$log/$step.out" $name.c
    # The parts about generated code compare its text.
    echo "$name.c" > "$log/$step.out"
    must cc -std=c11 -O2 -c $name.c -o $name.o
done
tool=$kamotsu
must cc -std=c11 -O2 -Wall -Wextra -Werror "$x1/caller.c" a-b.o a_b.o -o caller
program ./caller
[ "$(tail -1 "$log/index" | cut -d' ' -f3)" = 0 ] || { echo "$0: the caller failed" >&2; exit 1; }
