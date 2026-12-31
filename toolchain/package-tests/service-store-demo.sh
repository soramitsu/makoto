# The demonstration of examples/0.2/kvstore with every allocation failing
# once, in the interpreter and as compiled C, checked and as a release. A
# failed read prints the error and stops, also when the key is missing.
. "$here/lib-package.sh"
example kvstore
# Which allocation fails (0 is none), how many are tried, the status, and what
# is printed. The numbers are those of the statements of the demonstration.
outcome() { # NUMBER
    attempts=$1 ends=1
    case $1 in
    0) attempts=28 ends=0; printf 'green\n-\ngreen\n' ;;
    ?|1[0-5]) ;;                               # put twice
    16|17) echo 'out of memory' ;;             # the first read
    18|19|20) echo green ;;                    # delete
    21) printf 'green\nout of memory\n' ;;     # the read after it
    22|23|24|25|26) printf 'green\n-\n' ;;     # undo
    27|28) printf 'green\n-\nout of memory\n' ;; # the read after undo
    esac > expected
}
number=0
while [ $number -le 28 ]; do
    outcome $number
    status=0
    if [ $number = 0 ]; then set --; else set -- --alloc-fail-at $number; fi
    "$tool" --message-format json --package kvstore run "$@" > out 2> err || status=$?
    must test "$status" = $ends
    must cmp out expected
    must grep -qF "{\"allocations\":$attempts,\"exit_status\":$ends,\"kind\":\"run\",\"schema\":\"makoto.kamotsu.message.v0\",\"tasks_spawned\":0,\"unknown_checks\":0}" err
    # The program writes nothing to its standard error, and breaks no contract.
    if grep -v '^{' err || grep '"kind":"diagnostic"' err; then echo "$0: allocation $number" >&2; exit 1; fi
    number=$((number+1))
done
note 'the interpreter ends as expected in 29 runs'

# Only the generated file is changed: its allocator uses calloc for a new
# block and for growth. The number of calls is compared too, so that another
# allocator cannot leave out the failure.
cat > fault.c << 'END'
#include <stdlib.h>
static unsigned attempts, fail_at;
static void *try_calloc(size_t n, size_t size) {
    if (++attempts == fail_at) return NULL;
    return calloc(n, size);
}
#define calloc try_calloc
#define main run_demo
#include "store.c"
#undef main
#undef calloc

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    fail_at = (unsigned)atoi(argv[1]);
    int status = run_demo();
    return attempts == (unsigned)atoi(argv[2]) ? status : 3;
}
END
for mode in '' --release; do
    # The mode is one word or none.
    # shellcheck disable=SC2086
    "$makotoc" emit-c $mode kvstore > store.c 2> emitted || { cat emitted >&2; exit 1; }
    must cc -std=c11 -O2 fault.c -o demo
    number=0
    while [ $number -le 28 ]; do
        outcome $number
        status=0
        ./demo $number $attempts > out 2> err || status=$?
        must test "$status" = $ends
        must cmp out expected
        must test ! -s err
        number=$((number+1))
    done
    note "the compiled program${mode:+ with $mode} ends as expected in 29 runs"
done
