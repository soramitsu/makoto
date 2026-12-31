# A model with more exits than are expanded gives no cases, not even those
# before the limit, but two calls with equal inputs still have equal results.
. "$here/lib-model.sh"
{
    echo 'fn many(x: u8, dst: &mut u8) -> u8 {'
    n=0
    while [ $n -lt 16 ]; do
        echo "    if x == $n { dst = 2; return 1; }"
        n=$((n + 1))
    done
    printf '    dst\n}\n'
} | one_module symbolic symbolic makoto-linear/4
source=symbolic/src/window.mkt
pin_model symbolic 'fn many'
cat >> $source << 'END'

fn incomplete(x: u8, slot: &mut u8) -> u8
    ensures result == 1 || result == old(slot)
{
    many(x, &mut slot)
}
fn compare(x: u8, y: u8, a: &mut u8, b: &mut u8)
    requires x == y && a == b
{
    let u = many(x, &mut a);
    let v = many(y, &mut b);
    assert u == v && a == b;
}
END
cp $source original
edited() { # TEXT NEW_TEXT OPEN
    cp original $source
    if [ -n "$1" ]; then
        note "$1 becomes ${2:-nothing}"
        once $source "$1" "$2"
    fi
    coverage symbolic
    must test "$(open_rows | wc -l)" -eq "$3"
}
edited '' '' 1
edited ' || result == old(slot)' '' 1
edited 'x == y && a == b' 'x == y' 2
edited 'x == y && a == b' 'a == b' 2
