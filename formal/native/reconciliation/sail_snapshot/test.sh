#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    bin=$work/sail_snapshot
    sh "$here/../../toolchain.sh" "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$here" "$bin"
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
reject() {
    rc=0
    "$bin" "$@" >output 2>errors || rc=$?
    test "$rc" = 1 && test ! -s output || exit 1
}

# The original header generator determines the token spelling and ordering.
{
    echo '/* Minimal generated record declarations for the ABI reader. */'
    echo 'struct zProcState { uint64_t zEL; };'
    echo 'struct zz5vecz8z5bvz9 { size_t len; lbits *data; };'
    for name in SCR_EL3 HCR_EL2 CPTR_EL3 CPTR_EL2 CPACR_EL1 MAIR_EL1 TCR_EL1 \
                TTBR0_EL1 SCTLR_EL1 ID_AA64MMFR0_EL1 ESR_EL1 ESR_EL2 ESR_EL3; do
        echo "struct z${name}_Type { uint64_t zbits; };"
    done
} >model.c
"$bin" header model.c >generated.h
test "$(shasum -a 256 generated.h | cut -d' ' -f1)" = ac0dab12328dc2e4d1e80470ca211859a18f5ea9d140b6a8b95153d0a9fcaf35
for token in zProcState zz5vecz8z5bvz9 zTTBR0_EL1_Type zESR_EL3_Type; do
    sed "/struct $token /d" model.c >changed
    reject header changed
done
sed '$s/};//' model.c >changed
reject header changed
mkdir stage
reject snapshot model.c stage
grep -q 'different decoder snapshot' errors
reject model model.c stage
grep -q 'different generated model' errors
reject register model.c . stage
grep -q 'different Sail decoder' errors
cp model.c elf.c
reject runtime . stage
grep -q 'wrong Sail runtime elf.c' errors
ln -s model.c link
mkfifo fifo
for file in link fifo stage; do
    reject header "$file"
    reject snapshot "$file" stage
done
# Byte comparisons with both versions of the original observer adapter.
export LC_ALL=C
echo 'enum zBranchType { A, B };' >>model.c
for mode in continuous segmented; do
    mkdir "$mode"
    "$bin" adapter model.c "$mode"
    cmp generated.h "$mode/arm_snapshot.h"
    "$bin" "$mode" "$here/.." "$mode"
    reject "$mode" "$here/.." "$mode"
done
test "$(cat continuous/* | shasum -a 256 | cut -d' ' -f1)" = c208eadacab1b49d11e8d169dfc1afcf43904ca023fb2929e6e244295ce2f900
test "$(cat segmented/* | shasum -a 256 | cut -d' ' -f1)" = e97b0cafa4b042df9b72bb171bd7ee1e823d5e0fbc4768a66c985a189b96aaf4
cat model.c model.c >twice
reject adapter twice stage
printf 'uint64_t read_mem(uint64_t address) { return address; }\nvoid write_mem(uint64_t address, uint64_t byte) {}\n' >rts.c
"$bin" instrument rts.c >changed
test "$(shasum -a 256 changed | cut -d' ' -f1)" = dd96bbd11839d7a4675aae27279a6e7fc41bbfdf72a3f8fb05bd7b1f8a8780a1
cat rts.c rts.c >twice
reject instrument twice
reject instrument model.c
mkdir source
cp "$here"/../vector_trace.h "$here"/../regenerated_run.h "$here"/../step_stream.h \
    "$here"/../vector_sail.c "$here"/../vector_continuous.h source/
sed 's/sail_heap_index/other/' "$here/../step_stream.h" >source/step_stream.h
reject continuous source stage
reject segmented source stage
test -z "$(ls -A stage)"
echo 'Sail header matched. Missing records, different pins and nonregular inputs failed.'
