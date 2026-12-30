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
    # shellcheck disable=SC2086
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


# Assemble a complete report from privately generated observer records. The
# Rust calls above use the same eight relocations as the measured study.
study() { "$bin" "study-$1" payment-first work; }
decline() {
    if study "$1" >out; then
        echo "accepted changed study-$1" >&2
        exit 1
    fi
    test ! -s out
}
digest() { shasum -a 256 "$1" | cut -d' ' -f1; }
bytes_of() { od -An -v -tx1 "$1" | tr -d ' \n'; }
mkdir -p work/tools work/chain work/slices
echo compiler >work/tools/kamotsu
echo backend >work/tools/makotoc
zero body 3956
zero caller 1124
zero bridge 308
old=$(digest before)
new=$(digest after)
kernel=$(digest body)
printf '{"tools":{"kamotsu":"%s","makotoc":"%s"},"images":{"valid-first":"%s","payment-first":"%s"}}' \
    "$(digest work/tools/kamotsu)" "$(digest work/tools/makotoc)" "$old" "$new" >work/study.json
expect valid-first study-tools payment-first work
mv work/tools/makotoc saved
ln -s ../../saved work/tools/makotoc
decline tools
rm work/tools/makotoc
echo changed >work/tools/makotoc
decline tools
mv saved work/tools/makotoc
printf '{"report":{"batch":"%s","images":{"chain":"%s","slices":"%s"}}}' "$kernel" "$old" "$old" >work/previous
printf '{"report":{"batch":"%s","images":{"chain":"%s","slices":"%s"}}}' "$kernel" "$new" "$new" >work/observed
echo '{"repeat":false,"direct":false,"compare":false}' >work/options
expect "[\"caller\",\"$old\",\"$kernel\",544]" study-previous payment-first work
expect "[\"caller\",\"$new\",\"$kernel\",544]" study-current payment-first work
for kind in chain slices; do
    cp before "work/$kind/previous.measure"
    cp after "work/$kind/current.measure"
    printf '[[8,"%s"]]' "$(bytes_of before)" >"work/$kind/previous.code"
    printf '[[8,"%s"],[100,"%s"]]' "$(bytes_of after)" "$(bytes_of body)" >"work/$kind/current.code"
    printf '{"image_sha256":"%s","function_sha256":"%s"}' "$new" "$kernel" >"work/$kind/relink"
done
study body >work/body
cmp work/body body
for key in release goals core_row replay shared_core lean previous.controls current.controls; do
    echo '{}' >"work/$key"
done
echo "{\"delta_core\":\"sha256:$old\"}" >work/induction
expect "sha256:$old" study-delta payment-first work
printf '{"batch":{"sha256":"%s","frame_bytes":544,"paths":{"0":{"1":1}}},"lrat":{"paths":1},"controls":[]}' \
    "$kernel" >work/symbolic
echo '{"frame_bytes":160}' >work/current.project
cp work/current.project work/previous.project
printf '[1,2,3,80,"%s","%s"]' "$(bytes_of caller)" "$(bytes_of bridge)" >work/previous.packet
sed 's/,80,/,4,/' work/previous.packet >work/current.packet
study report >received
grep -Fq '"stack_bytes": 880' received
grep -Fq '"rust_edits": [' received
if command -v jq >/dev/null; then
    jq -e '.caller.stack_bytes == 880 and (.links.chain.rust_edits | length) == 8' received >/dev/null
fi
corrupt() {
    cp "work/$2" saved
    sed "$3" saved >"work/$2"
    decline "$1"
    mv saved "work/$2"
}
corrupt previous previous "s/$old/$new/"
corrupt current observed "s/$new/$old/"
corrupt body observed "s/$kernel/$old/"
corrupt delta induction 's/sha256/other/'
corrupt report symbolic 's/544/543/'
corrupt report symbolic 's/"paths":1/"paths":0/'
corrupt report current.project 's/160/152/'
corrupt report current.packet 's/,4,/,5,/'
corrupt report previous.packet 's/0000/1000/'
corrupt report chain/relink "s/$kernel/$old/"
cp work/body saved
: >work/body
decline report
mv saved work/body
corrupt report shared_core 'd'
corrupt report options 's/direct/other/'
echo changed >work/slices/current.measure
decline report
echo 'Checked payment study tool pins, body, caller, path counts and relink bindings.'
