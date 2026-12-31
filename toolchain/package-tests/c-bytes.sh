# The C of release libraries for loops and choices over bytes and words, on many inputs. The
# expected results come from models in fixtures/models, which follow the
# meaning of the source.
. "$here/lib.sh"
. "$here/lib-c.sh"
models=$fixtures/models
helpers='mk_order_bytes( mk_same_bytes( mk_shared_bytes('

note 'Ranges of bytes and of words'
library loops < "$fixtures/byte-loops.mkt"
cat "$fixtures/byte-loops-wide.mkt" "$fixtures/byte-loops.mkt" | library wide
words='WORDS=fn_filter, fn_intersect, fn_merge, fn_search'
for name in loops wide; do
    emit $name release
    # One definition and at least one use of each.
    # The names have no blanks.
    # shellcheck disable=SC2086
    count $name release $helpers
    case $name in
        loops) number=3 bytes='BYTES=fn_order, fn_equal, fn_shared' ;;
        wide) number=7 bytes='BYTES=fn_order, fn_equal, fn_shared, fn_below, fn_above, fn_wider, fn_beside' ;;
    esac
    note "$(awk -v COUNT=$number -v CASES=cases -v EXPECTED=expected -f "$models/byte-loops.awk")"
    for flags in '-std=c11 -fno-strict-aliasing -O2 -fwrapv' '-std=c11 -fno-strict-aliasing -O1 -fsanitize=address,undefined'; do
        note "$flags"
        link $name release loop_cases COUNT=$number "$bytes" "$words"
        agrees ./$name.release cases expected
    done
done

note 'Every difference in every short range'
library order < "$fixtures/byte-order.mkt"
emit order release
# shellcheck disable=SC2086
count order release $helpers
note "$(awk -v CASES=cases -v EXPECTED=expected -f "$models/byte-order.awk")"
for flags in '-std=c11 -fno-strict-aliasing -O2 -fwrapv' '-std=c11 -fno-strict-aliasing -O1 -fsanitize=address,undefined'; do
    note "$flags"
    link order release order_cases
    agrees ./order.release cases expected
done

note 'The order of two words'
while read -r type result less equal more; do
    cat <<END
fn rank_$type(x: $type, y: $type) -> $result {
    if x < y { $less } else if x == y { $equal } else { $more }
}
fn pair_$type(a: $type, b: $type, c: $type, d: $type) -> $result {
    if a == c { rank_$type(b, d) } else { rank_$type(a, c) }
}
END
done > ranks.mkt <<'END'
u64 u8 0 1 2
i64 u8 1 2 3
u32 u32 0 1 2
i16 u64 1 2 3
u8 u16 0 1 2
END
echo 'fn main() {}' >> ranks.mkt
library ranks < ranks.mkt
note 'A word that equals a key'
i=0
for key in u16:0x2f76 u16:1 u16:0xffff u32:0x2f76616c u32:0x80000000 u32:0x2f76762f u64:0x2f76616c7565732f u64:0x8000000000000005 u64:0xffffffffffffffff; do
    echo "fn key$i(flag: u8, x: ${key%:*}) -> u8 { if flag == 0 || x == ${key#*:} { 1 } else { 0 } }"
    i=$((i+1))
done > keys.mkt
echo 'fn main() {}' >> keys.mkt
library keys < keys.mkt
awk -f "$models/word-order.awk" > "$work/ranks.driver.c"
awk -f "$models/word-prefix.awk" > "$work/keys.driver.c"
for name in ranks keys; do
    emit $name release
    for flags in '-std=c11 -fno-strict-aliasing -O2 -fwrapv' '-std=c11 -fno-strict-aliasing -O1 -fsanitize=address,undefined'; do
        note "$flags"
        link $name release "$work/$name.driver.c"
        runs ./$name.release
    done
done
