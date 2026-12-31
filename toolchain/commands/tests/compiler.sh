# makotoc on whole programs: what a false claim, an open goal or a policy stops,
# which loops become parallel maps, and two libraries under one C caller.
. "$tests/lib.sh"
tool=${tool%kamotsu}makotoc
[ -x "$tool" ] || { echo "compiler.sh: no $tool" >&2; exit 1; }
root=$(CDPATH='' cd "$tests/../../.." && pwd -P)
# A new package with the manifest of examples/transfer.
like() { mkdir -p "$1/src"; cp "$root/examples/transfer/Kamotsu.toml" "$1/"; }
# Replace every TEXT of standard input. Neither has a slash.
swap() { sed "s/$1/$2/g"; }

note 'A false postcondition stops every output, and the program never starts'
like false
file false/src/main.mkt 'fn wrong() -> u8 ensures result == 7 { 8 }

fn main() uses io { print_str("started"); }'
run check false
run emit-core false
run emit-core --pretty false
run emit-c false
run emit-c --release false
run run false
file false/proofs/main/wrong.proof '-- @goal main::wrong#s999.postcondition.1 sha256:0000000000000000000000000000000000000000000000000000000000000000
ukehi_auto'
run obligations false
tree false

note 'A premise about a product proves nothing about a factor'
package product product -
file product/src/main.mkt 'fn check_bound(x: i32, y: i32, z: i32)
    requires (x as int) * (y as int) >= (z as int)
    requires x >= 0
{ assert (x as int) + 1 >= 1; }
fn main() {}'
brief emit-c product
sed '/requires x >= 0/d' product/src/main.mkt > main
mv main product/src/main.mkt
for command in check emit-core emit-c run; do run "$command" product; done

note 'The transfer example'
mkdir transfer
cp -R "$root/examples/transfer/." transfer
rm -rf transfer/target
run check transfer
brief emit-core transfer
brief emit-core transfer
brief emit-core --pretty transfer
brief emit-c transfer
brief emit-c --release transfer
brief obligations transfer
has 'bank::transfer#'
brief --message-format json obligations transfer
run run transfer
run emit-c --header transfer

note 'A loop is a parallel map only when its shift is bounded and it reads no output'
call='dispatch_apply_f(chunks,'
like shift
swap 'seed: u64)' 'seed: u64, shift: u32)\
    requires shift < 64' < "$root/examples/norito/benchmark/map.mkt" | swap '>> 30' '>> shift' > whole.mkt
cp whole.mkt shift/src/main.mkt
for release in '' --release; do brief emit-c ${release:+"$release"} shift; has "$call"; done
swap 'input\[i\] ^ seed' 'input[i] ^ out[0] ^ seed' < whole.mkt > shift/src/main.mkt
for release in '' --release; do brief emit-c ${release:+"$release"} shift; has "$call"; done
swap 'requires shift < 64' '' < whole.mkt > shift/src/main.mkt
for release in '' --release; do run emit-c ${release:+"$release"} shift; done
like signed
file signed/src/main.mkt 'fn transform(out: &mut [i32], input: &[i32], bits: u32)
    requires input.len() == out.len() && bits < 32
    ensures forall |k in 0..out.len()| out[k] == input[k] >> bits
{
    let mut i: usize = 0;
    while i < input.len()
        invariant i <= input.len() && input.len() == out.len()
        invariant forall |k in 0..i| out[k] == input[k] >> bits
        decreases input.len() - i
    {
        out[i] = input[i] >> bits;
        i += 1;
    }
}
fn main() {}'
brief emit-c --release signed
has '&& mk_bulk_map32_'
has 'mk_i_shr(x0_0,'
swap 'ensures forall |k in 0..out.len()| out\[k\] == input\[k\] >> bits' \
    'ensures forall |k in 0..out.len()| out[k] == input[k]' < signed/src/main.mkt > whole.mkt
mv whole.mkt signed/src/main.mkt
run emit-c --release signed

note 'A parallel map has to give the right result for every element'
mkdir -p map/src
for path in Kamotsu.toml src/main.mkt src/map.mkt src/map.spec.mkt; do cp "$root/examples/parallel-map/$path" "map/$path"; done
brief emit-c --release map
has "$call"
if [ "$(uname -s)" = Darwin ]; then
    cp "$log/whole" map.c
    cc -std=c11 -O2 map.c -o map-program && ./map-program || echo 'the program failed' > failed
    show failed
fi
swap 'out\[i\] = c + 1 + 1 + 1 + 1' 'out[i] = c + 1 + 1 + 1' < map/src/map.mkt > whole.mkt
mv whole.mkt map/src/map.mkt
run emit-c --release map

note 'A policy stops the output of a program that it does not admit'
like policy
file policy/src/main.mkt 'fn main() uses io { println(); }'
for policy in '[policy]
minimum_stage = "S1"' '[policy]
kernels = ["sha256:0000000000000000000000000000000000000000000000000000000000000000"]' '[capabilities]
allow = []'; do
    file policy/Kotowari.toml "$policy"
    run emit-c --release policy
    run run policy
done

note 'Two libraries whose names differ in one sign, in one C program'
for pair in a-b:dash a_b:under; do
    name=${pair%:*} stem=${pair#*:}
    package "$name" "$name" m
    file "$name/src/m.mkt" 'fn hidden(value: u8) -> u8 { value }
pub fn select(dst: &mut u8, n: u8, src: &[u8], input: Triple) -> Triple {
    dst = if src.len() == 0 { hidden(n) } else { src[0] };
    input
}'
    file "$name/src/m.spec.mkt" 'pub struct Triple { pub a: u64, pub b: u64, pub c: u64 }
pub fn select(dst: &mut u8, n: u8, src: &[u8], input: Triple) -> Triple
    ensures result == input
    ensures src.len() > 0 ==> dst == src[0];
example select(0 => 7, 4, [7], Triple { a: 1, b: 2, c: 3 }) == Triple { a: 1, b: 2, c: 3 };
example select(0 => 4, 4, [7], Triple { a: 1, b: 2, c: 3 }) != Triple { a: 1, b: 2, c: 3 };'
    brief emit-c --library --release "$name"
    has 'int main('
    cp "$log/whole" "$stem.c"
    brief emit-c --header "$name"
    has hidden
    cp "$log/whole" "$stem.h"
    brief --message-format json emit-c --library-json --release "$name"
    brief emit-c --library "$name"
    brief emit-c --library-json "$name"
done
file caller.c '#include "dash.h"
#include "under.h"
#include "dash.h"
int main(void) {
    uint8_t dst = 0, octet = 97;
    makoto_x3_612d62_slice_uint8_t bytes = {&octet, 1};
    makoto_x3_612d62_s0 value = {1, 17, 311};
    makoto_x3_612d62_s0 first = makoto_x3_612d62_1m_select(&dst, 3, &bytes, value);
    if (dst != 97 || first.f0 != 1 || first.f1 != 17 || first.f2 != 311) return 1;
    makoto_3a_b_slice_uint8_t empty = {&octet, 0};
    makoto_3a_b_s0 other = {4, 5, 6};
    makoto_3a_b_s0 second = makoto_3a_b_1m_select(&dst, 3, &empty, other);
    return !(dst == 3 && second.f0 == 4 && second.f1 == 5 && second.f2 == 6);
}'
if cc -std=c11 -O2 -Wall -Wextra -Werror dash.c under.c caller.c -o caller && ./caller; then note 'The C caller ends with 0'
else note 'The C caller failed'; fi
sed 's/ensures result == input/ensures false/' a-b/src/m.spec.mkt > spec
cp a-b/src/m.spec.mkt whole.mkt
mv spec a-b/src/m.spec.mkt
for option in --header --library --library-json; do run emit-c "$option" a-b; done
note 'A field with an option has no layout in C'
file a-b/src/m.mkt 'pub fn make() -> Field { Field { value: Some(5) } }'
file a-b/src/m.spec.mkt 'pub struct Field { value: Option<u8> }
spec fn expected() -> Field { Field { value: Some(5) } }
pub fn make() -> Field ensures result == expected();
example make() == expected();
example make() != Field { value: None };'
for option in --header --library --library-json; do run emit-c "$option" a-b; done

note 'Metal'
package word word word
file word/src/word.spec.mkt 'pub fn value() -> u8 ensures result == 12;
example value() == 12;
example value() != 13;'
set -- emit-metal --release --item word::value
brief "$@" word
brief "$@" --library-json --items-per-thread 4 word
has 'if (i >= count) break;'
brief "$@" --library-json --device-function word
has 'kernel void'
run emit-metal --release --item word::missing word
file word/src/word.mkt 'pub fn value() -> u8 { 11 }'
run "$@" word
