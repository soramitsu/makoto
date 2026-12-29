#!/bin/sh
# Synthetic text sections and paired clocks exercise the measured comparison rules.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/payment_links
else
    bin=$(CDPATH="" cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi

cd "$dir"
expect() {
    wanted=$1
    shift
    "$bin" "$@" >out
    test "$(cat out)" = "$wanted" || {
        echo "expected $wanted, received $(cat out)" >&2
        exit 1
    }
}
reject() {
    reason=$1
    shift
    if "$bin" "$@" >out 2>error; then
        echo "accepted changed $1" >&2
        exit 1
    fi
    test ! -s out
    grep -Fxq "$reason" error
}
zero() { dd if=/dev/zero of="$1" bs="$2" count=1 2>/dev/null; }
word() {
    value=$((0x$3))
    bytes=$(printf '\\0%03o\\0%03o\\0%03o\\0%03o' "$((value&255))" "$((value>>8&255))" \
        "$((value>>16&255))" "$((value>>24&255))")
    printf '%b' "$bytes" | dd of="$1" bs=1 seek="$2" conv=notrunc 2>/dev/null
}
flip() {
    cp after changed
    value=$(od -An -tu1 -j "$1" -N 1 after)
    printf '%b' "$(printf '\\0%03o' "$((value ^ 1))")" | dd of=changed bs=1 seek="$1" conv=notrunc 2>/dev/null
}
wrong='unexpected linked text edits'
extent='unexpected batch extent'
zero before 4052
cp before after
for pc in 837 838 839 840 841 842 843; do
    word after "$((64+4*pc))" 01000000
done
expect '{"batch_words":[837,838,839,840,841,842,843],"changed_bytes":7}' residual before after 64
for pos in 0 3411 3440 4051 "$((64+842*4+3))"; do
    flip "$pos"
    reject "$wrong" residual before changed 64
done
for offset in -4 65 100; do reject "$extent" residual before after "$offset"; done
dd if=after of=short bs=4051 count=1 2>/dev/null
reject "$extent" residual before short 64

zero before 3984
cp before after
word before 3056 f8687aeb
word before 3060 386869a3
word after 3056 386869a3
word after 3060 f8687aeb
expect '{"batch_words":[761,762],"changed_bytes":6}' leading before after 12
for pos in 0 3055 3056 3057 3058 3059 3060 3061 3062 3063 3064 3983; do
    flip "$pos"
    reject "$wrong" leading before changed 12
done
reject 'unexpected original loads' leading after before 12
reject "$wrong" leading before before 12
dd if=after of=short bs=3983 count=1 2>/dev/null
reject "$wrong" leading before short 12
for offset in -4 13; do reject "$extent" leading before after "$offset"; done

zero before 4096
cp before after
while read -r pc first second; do
    word before "$((24+pc*4))" "$first"
    word after "$((24+pc*4))" "$second"
done <<'WORDS'
762 f8687aeb f8687aa1
764 f8687aa1 f8687aeb
784 f8687b01 f8687b03
785 f86878a3 f86878a4
787 eb0b003f eb0b007f
788 fa440060 fa410080
796 ab0c008c ab0c002c
805 f8687a8b f8687aa4
806 f8687aa4 f8687a8b
894 aa0403e1 aa0103e4
WORDS
expect '{"batch_words":[762,764,784,785,787,788,796,805,806,894],"changed_bytes":12}' collected before after 24
for pc in -6 0 762 764 784 785 787 788 796 805 806 894; do
    flip "$((24+pc*4))"
    reject "$wrong" collected before changed 24
done
flip 4095
reject "$wrong" collected before changed 24
reject 'unexpected original instruction' collected after before 24
dd if=after of=short bs=4095 count=1 2>/dev/null
reject "$wrong" collected before short 24
for offset in -4 1; do reject "$extent" collected before after "$offset"; done

zero before 4404
cp before after
for pc in 1051 1058 1065 1072 1079 1086 1093 1100; do
    word before "$((4*pc))" 94000013
    word after "$((4*pc))" 94000000
done
expect '[1051,1058,1065,1072,1079,1086,1093,1100]' rust before after
flip 0
reject 'different Rust instructions' rust before changed
flip 4400
reject 'unexpected Rust call relocation' rust before changed

# Whole linked identities, including the repeat archive's rebuilt chain
# and slices. Keep the symbolic, LRAT and Ofuda readouts separate.
cat >links <<'JSON'
[{"batch":"kernel","images":{"chain":"a","slices":"b"}},
 {"batch":"kernel","images":{"chain":"ac","slices":"bc"}},
 {"chain":{"image_sha256":"a","rebuild_sha256":"ac","function_sha256":"kernel"},
  "slices":{"image_sha256":"b","rebuild_sha256":"bc","function_sha256":"kernel"}}]
JSON
expect true repeat links
for edit in '2s/kernel/other/' '2s/ac/a/;2s/bc/b/' '2s/bc/bc1/' '3s/kernel/other/'; do
    sed "$edit" links >bad
    reject 'unbound timing repeat' repeat bad
done
cat >proof <<'JSON'
[{"variant":"leading","batch":"image","ofuda":"release",
  "coverage":{"scalar":378,"sample":578,"pointer_frame_and_abi":33},
  "linked_image":{"first":1,"adapter":2,"batch":3,"panic":4,
  "closure_sha256":"closure","adapter_sha256":"bridge","batch_sha256":"image","image_sha256":"pinned"}},
 "leading",{"ofuda":"release"},
 {"ofuda":"release"},
 {"instructions":989,"sha256":"image"},
 {"body":"image"},
 {"first":1,"adapter":2,"batch":3,"panic":4,
  "closure_sha256":"closure","adapter_sha256":"bridge","batch_sha256":"image","image_sha256":"pinned"},
 "pinned"]
JSON
expect true call proof
for edit in '9s/:1/:5/' '9s/:2/:5/' '9s/:3/:5/' '9s/:4/:5/' '10s/"closure"/"x"/' \
            '10s/"bridge"/"x"/' '10s/"image"/"x"/' '10s/"pinned"/"x"/' \
            '9,10c\
 {},' '1s/"image"/"other"/' '11s/pinned/x/'; do
    sed "$edit" proof >bad
    reject 'unbound caller or image' call bad
done
for edit in '1s/leading/residual/' '1s/release/other/' '2s/578/577/' '5s/release/other/' \
            '6s/release/other/' '7s/989/988/' '7s/image/other/' '8s/image/other/'; do
    sed "$edit" proof >bad
    reject 'unbound call proof' call bad
done

# A repeat supersedes the first study. Neither a missing block nor
# a final missed comparison can be hidden by the original 18 wins.
printf '%s' '{"timing":{"wall_passes":18,"unique_blocks":18}}' >single
expect true faster single
for pair in '36 36 true' '36 35 false' '35 35 false' '0 0 false'; do
    set -- $pair
    printf '{"timing":{"wall_passes":18,"unique_blocks":18},"paired_timing":{"wall_passes":%s,"unique_blocks":%s}}' \
        "$2" "$1" >paired
    expect "$3" faster paired
done

# Include a clock just beyond 2^63 and a tie at twice the CPU reading.
awk 'BEGIN {
    printf "[["
    for (i=1;i<=36;i++) {
        if (i>1) printf ","
        printf "[[%d,8,10,4],[18446744073709551615,9,9223372036854775808,4]]",i
    }
    printf "],[[[1,8,10,4]]]]"
}' >timing
expect '{"unique_blocks":36,"pairs":72,"over_twice_cpu":52}' blocks timing
sed 's/\[\[\[1,8,10,4\]\]\]\]$/[[[1,8,10,4],[18446744073709551615,9,9223372036854775808,4]]]]/' timing >overlap
reject 'reused reference timings' blocks overlap
printf '%s' '[["reference block"],["reference block"]]' >reference
reject 'reused reference timings' blocks reference
printf '%s' '[[],[]]' >empty
reject 'incomplete matched comparison' blocks empty
echo 'Checked three payment schedules, Rust calls, release identities and paired clocks.'
