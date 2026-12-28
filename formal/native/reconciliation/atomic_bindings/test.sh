#!/bin/sh
# Reduced Sail and C fragments list the operations in opposite orders.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if test "$#" = 0; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin="$work/target/debug/atomic_bindings"
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
cp "$here/fixtures/arms.sail" sail
cp "$here/fixtures/arms.c.in" generated
cp "$here/Cases.lean.in" template
"$bin" sail generated template >combined
head -n1 combined |jq -cS . >table
tail -n+2 combined >ClosureAtomicCases.lean
test "$(shasum -a 256 table | cut -d' ' -f1)" = 89aa9ce15d1d896ab8761274041dfe88d6661b3c72684b841f2c141d3387db2c
test "$(shasum -a 256 ClosureAtomicCases.lean | cut -d' ' -f1)" = 9d1073bfb75328efbfe41343c567d06aaec8b91ccf78937bb1488d22fc8b5348
reject() {
    if "$bin" "$@" >out 2>err || [ -s out ]; then
        echo "accepted changed input $*" >&2
        exit 1
    fi
    grep -q 'invalid atomic operation binding' err
}
for edit in 's/oldvalue + operand/oldvalue | operand/' 's/Op_ADD/Op_CAS/' 's/Op_ADD/Op_MISSING/' \
            's/PhysMemRead/load/' 's/PhysMemWrite/store/' 's/BigEndianReverse/reverse/' \
            's/return(oldvalue)/return(newvalue)/' 's/if not_bool(cmpfail)/if cmpfail/' \
            's/EOR(oldvalue, operand)/EOR(operand, oldvalue)/'; do
    sed "$edit" sail >bad
    ! cmp -s sail bad || exit 1
    reject bad generated template
done
for edit in 's/min_int/max_int/' 's/neq_bits/eq_bits/' 's/not(zcmpfail)/zcmpfail/' \
            's/zinteger_subrange/drop/' 's/INT64_C(1)/INT64_C(2)/' 's/length_lbits/wrong/' \
            's/if (zgaz315094)/if (false)/' 's/zPhysMemRead/missing/' 's/zPhysMemWrite/missing/' \
            's/zreverse_endianness/wrong/' 's/zghz313792/wrong/' 's/sail_unsigned/sail_signed/' \
            's/case_900:/case_88:/' 's/not_bits(/forbidden(/' 's/xor_bits/or_bits/' \
            's/zcbz32680/wrong/' 's/goto finish_match_14553;//'; do
    sed "$edit" generated >bad
    ! cmp -s generated bad || exit 1
    reject sail bad template
done
sed 's/@2@/@4@/' template >bad
reject sail generated bad
echo 'Matched eleven atomic alternatives, independent Lean output and 27 refusals.'
if [ "${ATOMIC_CHECK_LEAN:-0}" = 1 ]; then
    export LEAN_PATH="$work" LEAN_NUM_THREADS=1
    for name in ConcreteRam ConcreteRamRead ConcreteRamWrite ConcreteRamBlocks ClosureStorage ClosureEffects ClosureAtomicCases ClosureAtomic; do
        if [ "$name" != ClosureAtomicCases ]; then cp "$here/../$name.lean" .; fi
        lean -j1 -s131072 -DwarningAsError=true -o "$name.olean" "$name.lean"
        leanchecker "$name"
    done
fi
