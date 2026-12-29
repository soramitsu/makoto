#!/bin/sh
# Run only in the caller's new private directory with its generated plan.
set -eu
cd "$1"
gmp=$2
clang -dM -E -x c /dev/null >compiler-macros
grep -q '^#define __BYTE_ORDER__ __ORDER_LITTLE_ENDIAN__$' compiler-macros || {
    echo 'little endian required' >&2
    exit 1
}
clang -std=c11 -O2 -Wall -Wextra -Werror -I "$gmp/include" callback_fixture.c -L "$gmp/lib" -lgmp -o fixture
while IFS= read -r name; do
    mkdir "$name"
    (
        cd "$name"
        rc=0
        ../fixture <"../$name.input" >stdout 2>stderr || rc=$?
        printf '%d\n' "$rc" >status
    )
done <plan
