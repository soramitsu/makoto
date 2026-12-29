#!/bin/sh
# Regenerate and establish whole 0.1 library statement inventories. Source
# and archive hashes were independently compared with the pinned releases.
set -eu
export LC_ALL=C
derive=$1
driver=${2:-}
seed=${3:-}
checked=${4:-}
test "$#" = 1 || test "$#" = 4
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
pinned=$here/source-pinned
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

run_library() {
    code=0
    "$derive" source-archive-v1 "$1" "$2" >"$tmp/result" || code=$?
    if [ "$code" != "$3" ]; then
        cat "$tmp/result" >&2
        echo "Unexpected source proof status $code for $1 with $2" >&2
        exit 1
    fi
    if [ "$code" = 1 ]; then test ! -s "$tmp/result"; fi
}

prove_library() {
    name=$1
    path=$2
    count=$3
    module=$4
    run_library "$path" "$pinned/$name.pin" 0
    grep -q "^total $count .* open 0$" "$tmp/result"
    if [ -n "$driver" ]; then
        "$driver" source "$path" >"$tmp/input"
        for action in --build --build-checked; do
            translator=$seed
            if [ "$action" = --build-checked ]; then translator=$checked; fi
            "$translator" <"$tmp/input" >"$tmp/direct.c"
            "$derive" source-archive-v1 "$path" "$pinned/$name.pin" "$action" >"$tmp/verified.c"
            cmp "$tmp/verified.c" "$tmp/direct.c"
            "${CC:-cc}" -std=c11 -Werror=return-type -DMAKOTO_TEST "$tmp/verified.c" -o "$tmp/library"
            "$tmp/library"
        done
    fi
    echo "$name established all $count pinned statements."
    cp -Rp "$path" "$tmp/$name"
    echo '// modified implementation' >>"$tmp/$name/src/$module.mkt"
    run_library "$tmp/$name" "$pinned/$name.pin" 1
    cp "$path/src/$module.mkt" "$tmp/$name/src/"
    echo '// modified companion' >>"$tmp/$name/src/$module.spec.mkt"
    run_library "$tmp/$name" "$pinned/$name.pin" 1
    cp "$path/src/$module.spec.mkt" "$tmp/$name/src/"
}

prove_library aead "$pinned/aead" 54 aead
prove_library crc32fast "$pinned/crc32fast" 103 crc32fast
prove_library unicode_ident "$pinned/unicode_ident" 50 unicode_ident
prove_library simdutf8 "$here/norito-pinned/simdutf8" 305 simdutf8
prove_library ctr "$pinned/ctr" 26 ctr32_be
prove_library sha2 "$here/norito-pinned/sha2" 655 sha2
run_library "$tmp/aead" "$pinned/crc32fast.pin" 1
run_library "$tmp/crc32fast" "$pinned/aead.pin" 1

# Give each wrong implementation the exact source and statement hashes
# it actually produces. Its false obligation must reach the proof checker.
reject_claim() {
    sed "$2" "$pinned/$1/src/$1.mkt" >"$tmp/$1/src/$1.mkt"
    echo "makoto-source-archive/1 archive-coverage-v151 sha256:$3 sha256:$4 $5" >"$tmp/mutant"
    run_library "$tmp/$1" "$tmp/mutant" 3
    grep -Fxq "open $6" "$tmp/result"
    grep -q "^total $5 .* open 1$" "$tmp/result"
    for action in --build --build-checked; do
        code=0
        "$derive" source-archive-v1 "$tmp/$1" "$tmp/mutant" "$action" >"$tmp/rejected.c" 2>"$tmp/error" || code=$?
        test "$code" = 3
        test ! -s "$tmp/rejected.c"
        grep -Fxq "open $6" "$tmp/error"
    done
}

reject_claim aead 's/assert actual2 == Some(35usize);/assert actual2 == Some(36usize);/' \
    be73ba0b19b9c3a6954880d35fc44e15265774b4178b8d414e86187c292f1705 \
    76dc4fb81b21b091e20abb147f94b15566dbdf34e55484f1ad2b69812319fab4 54 \
    'aead::tag_and_nonce_extents_include_empty_and_exact_fit#s6.assert.1'
reject_claim crc32fast 's/^    state\.bytes$/    0/' \
    58bbba60f2d219b87d6cae515d0de112ff9b1c39521c1606367c3634400eeefe \
    47e70033a14d4c9ea712494f46e42405ada01a8ae281ad481088c79fa4bc03f9 103 \
    'crc32fast::total_len#s0.postcondition.1'
reject_claim unicode_ident 's/\[18u8, 0, 0\]/[17u8, 0, 0]/' \
    18fdb4b5f5f62f8eddab4e341763f5062fea64d818e2105d1d7f1caa69a1cfac \
    db32fef12df455b0286f8febde94ce15411779e2ed4a712b80e100a55ed38839 50 \
    'unicode_ident::unicode_version#s1.postcondition.1'
echo 'Changed sources, crossed pins and independently pinned false statements refused.'
