# Windows of arrays inside records, lent together with fields beside them.
# Each side has its goal, and an empty window opens only its own.
. "$here/lib-proof.sh"
one_module fields fields makoto-linear/4 << 'END'

struct Row { bytes: [u8; 6], flag: u8 }
struct Pair { left: Row, right: Row }
fn put(a: &mut [u8], b: &mut u8, c: &mut u8, d: &[u8])
    requires a.len() > 0
    requires d.len() > 0
{
    a[0] = d[0];
    b = 8;
    c = 9;
}
fn fan(p: &mut Pair) {
    put(&mut p.left.bytes[0..2], &mut p.left.bytes[2], &mut p.right.flag, &p.right.bytes[0..2]);
}
END
source=fields/src/window.mkt
cp $source original
kind=makoto-linear/4-field-slice/1
coverage fields
cp rows first
must test "$(wc -l < rows)" -eq 10
must test -z "$(open_rows)"
native_release fields fields
for side in left right; do
    if [ $side = left ]; then id='window::fan#s3.precondition.1' at=9; else id='window::fan#s3.precondition.2' at=10; fi
    must test "$(sed -n ${at}p first | cut -d' ' -f1,5)" = "$id $kind"
    evidence_has "$id" ".profile \"$kind\"" '.prepared true'
    with_evidence 'the profile of vectors' "$id" 'set .profile "makoto-linear/4-vector-slice/1"'
    with_evidence 'not prepared' "$id" 'drop .prepared'
    without_weights "$id"
    note "An empty window on the $side"
    once $source "$side.bytes[0..2]" "$side.bytes[0..0]"
    coverage fields
    must test "$(open_rows)" = "$id"
    cut -d' ' -f1 rows > names
    cut -d' ' -f1 first | must cmp - names
    must test "$(sed -n ${at}p rows | cut -d' ' -f6)" != "$(sed -n ${at}p first | cut -d' ' -f6)"
    json --package fields build --release --unreviewed
    brief
    cp original $source
done
