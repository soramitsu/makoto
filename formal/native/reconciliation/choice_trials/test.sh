#!/bin/sh
# The previous reader fixed the byte hashes. observed.bin.gz came from
# a fresh independent run of the eight generated C loops.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/choice_trials
else
    bin=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
matches() {
    test "$(shasum -a 256 "$1" | cut -d' ' -f1)" = "$2"
}
reject() {
    if "$bin" "$@" > out 2> err || [ -s out ]; then
        echo "unexpected acceptance of $*" >&2
        exit 1
    fi
    grep -q 'invalid MOPS choice' err
}

"$bin" trials > packet
head -n 1 packet > counts
tail -c 50400 packet > requests
matches requests 993e59c554544e0046fbe97010f83e5303500dd186f7926b04a4957808f2e7c4
test "$(cat counts)" = '{"badSlice":252,"blocks":9030,"tags":1806,"trials":900,"zeroStore":168}'
gzip -dc "$here/observed.bin.gz" > observed
matches observed 5b2e6758c2a732f4582983050d720754e02e4fe1a4e6d7c8fd1b49eeb6941c31
"$bin" verify observed > replay
cmp replay counts
for n in 0 32 1536 1400255; do
    cp observed bad
    printf '\377' | dd of=bad bs=1 seek=$n conv=notrunc 2>/dev/null
    reject verify bad
done
head -c 1400255 observed > bad
reject verify bad
echo 'Matched 900 requests and all 43,758 C observations, including both zero-size exits.'

plan=$here/choices.json
fixtures=$here/../mops_loops/fixtures
i=0
for name in cpy cpyf set setg; do
    "$bin" bind "$i" "$fixtures/$name.json" >> rows
    sed 's/SizzeChoice/OtherChoice/g' "$fixtures/$name.json" > bad
    reject bind "$i" bad
    sed 's/zMem_set/zMem_other/g' "$fixtures/$name.json" > bad
    reject bind "$i" bad
    sed 's/"assert"/"other"/g' "$fixtures/$name.json" > bad
    reject bind "$i" bad
    i=$((i+1))
done
matches rows 2eeb2264bce23bf3e94adba2d986b1b3f42178f08a2e8e4fce055ba2bec6da86
jq -cs '{cpy:.[0],cpyf:.[1],set:.[2],setg:.[3]}' \
    "$fixtures/cpy.json" "$fixtures/cpyf.json" "$fixtures/set.json" "$fixtures/setg.json" > programs
"$bin" calls programs > names
matches names cbcf3edc7c8dbaeea2591bedb64b6b807d3cb331c1ff634a5a231f4b96c2e050
sed 's/"DIV"/"MOD"/g' "$fixtures/setg.json" > bad
reject bind 3 bad
jq -c '.targets as $t | [[range(4)|[0,1,2,3,4]],
        [["d",0,"other"]]+[range(40)|["d",.,$t[.%4]]]]' "$plan" > signatures
"$bin" sites "$plan" signatures > sites
jq -e 'length==40 and .[0][0]==1 and .[39][0]==40' sites > /dev/null
for edit in '.[0][3]|=.[1:]' '.[1][2][2]="other"' '.[1]+=[.[1][2]]'; do
    jq -c "$edit" signatures > bad
    reject sites "$plan" bad
done
echo 'Checked both variants for all four operations, two nested tag loops and forty labels.'

jq -c '.alignment|map_values(join(" "))' "$plan" > alignment
"$bin" alignment "$plan" alignment > chain
jq -e --slurpfile doc "$plan" '.==$doc[0].alignment' chain > /dev/null
jq -c '.zMem_set__2|=split(" ")|.zMem_set__2|=reverse|.zMem_set__2|=join(" ")' alignment > bad
reject alignment "$plan" bad
jq -c '(.sail | map_values(join("\n"))) + {
    (.targets[0]):"CONVERT_OF(sail_int, mach_int)(&zghz3117426, INT64_C(1));",
    (.targets[1]):"CONVERT_OF(sail_int, mach_int)(&zghz3117733, INT64_C(1));",
    zfdiv_int:"(&zghz314, INT64_C(0));gt(zm, zghz314);(&zghz38, INT64_C(0));lt(zm, zghz38);",
    "sail.c":"void tdiv_int(sail_int *rop, const sail_int op1, const sail_int op2)\n{\n  mpz_tdiv_q(*rop, op1, op2);"}' "$plan" > premises
test "$("$bin" premises "$plan" premises)" = ok
for edit in 's/CPYSizeChoice/SETSizeChoice/' 's/INT64_C(1)/INT64_C(0)/' 's/gt(zm/lt(zm/' 's/mpz_tdiv_q/mpz_fdiv_q/'; do
    sed "$edit" premises > bad
    reject premises "$plan" bad
done

cat "$here/sample.c.in" "$here/loops.c.in" > model
printf '[[675,889],[891,1115]]\n' > spans
"$bin" patch "$plan" spans model > patch
matches patch a0f5dca95330c194642e5fd561578d1d8f508d33b10d17a20b128b01881d1507
sed 's/INT64_C(0)/INT64_C(2)/g' model > bad
reject patch "$plan" spans bad
cat model model > bad
reject patch "$plan" spans bad
"$bin" loops 0 "$here/loops.c.in" "$here/Run.c.in" > code
matches code b43f4cab635a33768f61b1a6c629dd44e090305acd6f6a3eaa80a675b71a1a75
for edit in 's/goto while_21/goto while_23/' 's/zgsz32/zgsz31/' 's/exception_14/exception_x/'; do
    sed "$edit" "$here/loops.c.in" > bad
    reject loops 0 bad "$here/Run.c.in"
done
head -n 1 patch | jq -c --rawfile loops "$here/loops.c.in" '[.[1],[range(4)|$loops]]' > driver
set -- "$here/Prelude.c.in" "$here/Observer.c.in" "$here/Run.c.in" "$here/Main.c.in"
"$bin" driver "$plan" driver model "$@" > generated
matches generated 0772eee3384beb70ca9fe0215b97e1ec923ae539d024f47cbff617867289f724
sed 's/zneq_int/zother_int/' model > bad
reject driver "$plan" driver bad "$@"
sed 's/25036e/b5036e/' "$plan" > bad
reject driver bad driver model "$@"
echo 'Matched the alignment chain, C patch, definitions and complete synthetic driver.'
