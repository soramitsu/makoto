#!/bin/sh
# Capabilities are chosen for a complete program. Check statement bytes
# against the independent, verified Ukehi exports, plus the stream's
# commitment to the same function and example groups.
set -eu
if [ "$#" != 1 ]; then
    echo "usage: $0 BIN" >&2
    exit 2
fi
derive=$1/makoto-derive
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-slice-domains.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

check_archive() {
    "$derive" "$1" "$work/source" > "$work/archive"
    if command -v sha256sum >/dev/null 2>&1; then
        hash=$(sha256sum < "$work/archive")
    else
        hash=$(shasum -a 256 < "$work/archive")
    fi
    test "${hash%% *}" = "$2"
}

check_full() {
    check_archive inventory-full "$1"
    "$derive" replay-stream "$work/source" > "$work/stream"
    echo "makoto-stream-replay/1 $2 sha256:$3" | cmp - "$work/stream"
}

reject() {
    sed "$2" "$work/source" > "$work/fault"
    if cmp -s "$work/source" "$work/fault"; then echo "Mutation absent $2" >&2; exit 1; fi
    for mode in inventory-full replay-stream; do
        rc=0
        "$derive" "$mode" "$work/fault" > "$work/bad" 2> "$work/err" || rc=$?
        test "$rc" = 1
        test ! -s "$work/bad"
        grep -q "^Cannot establish $1#" "$work/err"
    done
}

# A program without 0.2 features retains both legacy limits.
cat > "$work/source" <<'MKT'
fn words(xs: &[u64]) -> usize {
    assert xs.len() <= 65535;
    return xs.len();
}

fn bytes(xs: &[u8]) -> usize {
    assert xs.len() <= 67108864;
    return xs.len();
}

fn main() {}
MKT
check_full 747eb694cdee624e9cec8e72f3f7b89068b53bcd86b79b29fb95df9bea6e47d9 \
    2 0f96706836fdb6e273bc0a10089be5b49b4c355ea2d83a93305850507b1aa9e1
reject main::words 's/65535/65534/'
reject main::bytes 's/67108864/67108863/'
reject main::words 's/fn main() {}/fn main() uses alloc { let mut dst: Vec<u8> = vec_new(); }/'

# Signed and unsigned scalar widths are independent of the length bound.
cat > "$work/source" <<'MKT'
fn scalar(x: u8, y: u16, z: u32, w: u64, n: usize, lo: i32, hi: i64, xs: &[u8], ys: &[u64]) -> bool {
    assert x >= 0;
    return true;
}
fn main() {}
MKT
check_full 2e7c1d143d9459c67723256cc1cd2321a062438793fd3cbaae8c74c8fa9d0a82 \
    1 d6b2c0fbef66a6e62a8d6fbf62d78aa61136c1425279cc60b5a932b2663b5e4b
# The original inventory mode preserves the earlier archive bytes.
check_archive inventory 59ea889deef068ec916307587341820e8b6d223d780453187539541ac47f8d77

# A fixed array has an exact length.
cat > "$work/source" <<'MKT'
fn fixed(a: &[u64; 2], x: u8, y: u32, z: u64, n: usize, b: &[u8], c: &[u64]) -> bool {
    assert x >= 0;
    return true;
}
fn main() {}
MKT
check_full 3fd74b1183a579875ccf120b4df3c1ae9e2b3fb0debc04ca9acdb759bac066e0 \
    1 e324e151d445996db724ca99d2db536d25c7a0212da079e6ff3e7ea0983673bb

# The original console effects leave the legacy byte limit intact.
cat > "$work/source" <<'MKT'
fn bytes(xs: &[u8]) -> usize {
    assert xs.len() >= 0;
    return xs.len();
}

fn main() uses io {
    print_uint(5);
}
MKT
check_full d9c6acd7848c8d9ece31bec498e13d1d3ca13a3fd265662b8b387089aeaae7bf \
    1 7a83be623f5c251f5106f82ae506e0a939551a0e0847616a9d02ade743c142a2

# A Core loan of a byte string widens all slices.
cat > "$work/source" <<'MKT'
fn bytes(xs: &[u8]) -> bool {
    if xs.len() == 0 { return false; }
    return xs[0] != 0;
}
fn main() {
    let read = bytes(b"X");
    assert read || !read;
}
MKT
check_full 7414b5f2e46ca3687ac636d0352fe20ad8f680408656861447cd86c72d42b652 \
    2 fe0ce619c71deb1aa2404d0dccc60cf544764ab4f7417713b336438a6f0e5ee1

# A range projection is also a 0.2 construct.
cat > "$work/source" <<'MKT'
fn words(xs: &[u64]) -> bool {
    if xs.len() == 0 { return false; }
    return few(&xs[0..1]);
}
fn few(xs: &[u64]) -> bool { return xs.len() > 0; }
fn main() {}
MKT
check_full afc924c0921d02d0107a08943b2142e935c036e787d93d84e719c7893bbb1389 \
    2 220a17fc00db9daa9e337d5e9ff074b8315888e4eff23b4b7bcab3eda939a40c

# Writable and read-only slices share the program's length domain.
cat > "$work/source" <<'MKT'
fn store(xs: &mut [u8], ys: &[u8], zs: &[u64]) -> bool {
    if xs.len() == 0 || ys.len() == 0 || zs.len() == 0 { return false; }
    xs[0] = ys[0];
    return true;
}

fn main() uses alloc {
    let mut dst: Vec<u8> = vec_new();
    assert dst.len() == 0;
}
MKT
check_full 00e7c76f2de50bd90d515fff5fea67ac9862d0fba8a25f855ba3b7bf179eaf8a \
    3 35213c799e367156eb7f2beacb8a77f2bb3b1d53bb15cd911503570c7439a288

# The loop invariant and exit state must use identical bounds.
cat > "$work/source" <<'MKT'
fn sum(xs: &[u64]) -> usize {
    let mut i: usize = 0;
    while i < xs.len()
        invariant i <= xs.len()
        decreases xs.len() - i
    {
        i += 1;
    }
    assert i == xs.len();
    return i;
}

fn main() {}
MKT
check_full 35ec33b6510a42f69222cc060c7e558bd4e34b53f780f4dd5c5b9be7d89f8c29 \
    5 6730b3de2b2bf692d6492c2c29b6f8245f16b39bee6297c9ae538d318590aec4

# A mutable call creates an additional, independently bounded slice.
cat > "$work/source" <<'MKT'
fn fill(xs: &mut [u8], words: &[u64]) {
    if xs.len() == 0 || words.len() == 0 { return; }
    xs[0] = 5;
}

fn store(xs: &mut [u8], words: &[u64]) {
    fill(&mut xs, &words);
    assert xs.len() <= 67108864;
}

fn main() {}
MKT
check_full dac51dd287e2f0d2802023ce240d862914a1e2ff4bb285e107b848ceec9f17bd \
    2 575b569a89f0e4c36ace84833648806e27774846a238d79913b56083c708d101

# A byte string in a closed example alone does not create a Core loan.
cat > "$work/source" <<'MKT'
mod checks;
fn main() {}

#file checks
pub fn bytes(xs: &[u8]) -> usize {
    return xs.len();
}

pub fn words(xs: &[u64]) -> usize {
    return xs.len();
}

#spec checks
pub fn bytes(xs: &[u8]) -> usize
    ensures result == xs.len();

example bytes(b"X") admits 1;
example bytes([1,2]) forbids 1;

pub fn words(xs: &[u64]) -> usize
    ensures result == xs.len();

example words([4]) admits 1;
example words([]) forbids 3;
MKT
check_full b92a10e95a35681315f5b4847188cbe991847af7f4e594e64890da5ee4b1d1dd \
    10 f1063a653a1b72265366334e74fdbf4cc9812628abc790e68d986fc5773eeee3

# The same companion and examples acquire wide lengths from the root.
cat > "$work/source" <<'MKT'
mod checks;
fn main() uses alloc {
    let mut dst: Vec<u8> = vec_new();
    assert dst.len() == 0;
}

#file checks
pub fn bytes(xs: &[u8]) -> usize {
    return xs.len();
}

pub fn words(xs: &[u64]) -> usize {
    return xs.len();
}

#spec checks
pub fn bytes(xs: &[u8]) -> usize
    ensures result == xs.len();

example bytes(b"X") admits 1;
example bytes([1,2]) forbids 1;

pub fn words(xs: &[u64]) -> usize
    ensures result == xs.len();

example words([4]) admits 1;
example words([]) forbids 3;
MKT
check_full 4425e20f03bbd2b04a12cdb2dda28cd7bf06c6720c17bce3b9ad4beb500635ab \
    11 162f0a701c3ff9283f284df610156b1d9680f2fad5f60bd1176a7ca67b423d77

# A unit example with a requirement produces three separate obligations.
cat > "$work/source" <<'MKT'
mod checks;
fn main() {}

#file checks
pub fn check(xs: &[u64]) {
    assert xs.len() > 0;
}

#spec checks
pub fn check(xs: &[u64])
    requires xs.len() > 0
    ensures xs.len() > 0;

example check([7]);
example check([2, 3]);
MKT
check_full 3f9260701ee96006b2bf620cd4a93aa196214eed15729ae04ab44ab730138e89 \
    8 e7dc98287fb65866ddcf1e509cadf01f57dc2549bbcd8e34e95c239ae22808e4
reject checks::@example1 's/example check(\[7\])/example check([])/'

# A unit result adds no domain conjunct.
cat > "$work/source" <<'MKT'
mod checks;
fn main() {}

#file checks
pub fn check(xs: &[u8]) {}

#spec checks
pub fn check(xs: &[u8])
    ensures xs.len() <= 67108864;

example check(b"abc");
MKT
check_full 7fbb9b95a5a85f2e1ba5f5f0a6125de763a56adb343c9298ca875cd573b86abd \
    3 e6fdca055c66178063b9a9b575b3d28dfc037a8ecc894ff224b9bfa950a8afa3

# Trailing Boolean parameters and results add no domain conjuncts.
cat > "$work/source" <<'MKT'
mod checks;
fn main() {}

#file checks
pub fn check(xs: &[u8], yes: bool) -> bool {
    return yes;
}

#spec checks
pub fn check(xs: &[u8], yes: bool) -> bool
    ensures result == yes;

example check(b"abc", true) admits true;
example check([], false) forbids true;
MKT
check_full 1aa7a618fd8f9393ffc7ad39218fd3e4302ecb826209b8555d2ab07e7ba84a5f \
    5 0b3058c88787b15cd90cf9ea88760a0a30fb9100fe0e095aa6dad7d75cb1b65f

# Borrowing a named byte array creates a constant loan.
cat > "$work/source" <<'MKT'
const DATA: [u8; 2] = [5, 6];

fn check(xs: &[u8]) {
    assert xs.len() >= 0;
}

fn main() {
    check(&DATA);
}
MKT
check_full 5fb6bf2238ff058f15e22b4a20aa0be106a2d05949bc5cf5136db1f2582bd772 \
    1 0f590c4758cdf3ef36ddd815bbab2da4a29b4634ccf03cf83894db0ccad34b50
reject main::check 's/xs.len() >= 0/xs.len() <= 67108864/'

# An unborrowed byte string initializer creates no constant loan.
cat > "$work/source" <<'MKT'
const DATA: [u8; 2] = b"hi";

fn check(xs: &[u8], ys: &[u64]) {
    assert xs.len() >= 0;
    assert ys.len() >= 0;
}

fn main() {}
MKT
check_full 7098fd36fb6450d10186ba146aeb1486e2b1641609524a00d06b4282235c28a5 \
    2 c8b9ac6bac0445de0b2265d0b0e878a280df63a7fa866b60f370c96e684b5127

# Unused constant types affect every slice in the package.
cat > "$work/source" <<'MKT'
const WIDE: u128 = 12;

fn check(xs: &[u8], ys: &[u64]) {
    assert xs.len() >= 0;
    assert ys.len() >= 0;
}

fn main() {}
MKT
check_full 6c4442c7313b44aa4735a825c363dc54826016908aedf7e0dbe03385c85baa51 \
    2 10dc702caec2c7b1ad25a9165cb84dee1c7fbcc5432aed18dcc2debac7c3477a
reject main::check 's/ys.len() >= 0/ys.len() <= 65535/'

# A parameter shadows a table of the same name.
cat > "$work/source" <<'MKT'
const DATA: [u8; 2] = [0,1];

fn check(xs: &[u8]) {
    assert xs.len() >= 0;
}
fn shadow(DATA: &[u8]) {
    check(&DATA);
}

fn main() {}
MKT
check_full 3125fbbabf8004f21c1ece538b21fbf756ddae6b342c200bc470f14e2be188d0 \
    1 4a87556e6fbec5d42c65af36326a28383f008daddb6ae25c2cf836c2431c98ef

# A local shadows the table only until the end of its block.
cat > "$work/source" <<'MKT'
const DATA: [u8; 1] = [0];
fn tap(xs: &[u8]) {}
fn read() {
    if true {
        let DATA: [u8; 1] = [1];
        tap(&DATA);
    }
    tap(&DATA);
}

fn check(xs: &[u8], ys: &[u64]) {
    assert xs.len() >= 0;
    assert ys.len() >= 0;
}

fn main() {}
MKT
check_full 6c4442c7313b44aa4735a825c363dc54826016908aedf7e0dbe03385c85baa51 \
    2 e60dae0504f2c51f514fcbc51325bf1ec8e3f40d07fdd5c6e29058d996e336bd
reject main::check 's/ys.len() >= 0/ys.len() <= 65535/'

# An initializer can still borrow the table it will shadow.
cat > "$work/source" <<'MKT'
const DATA: [u8; 1] = [0];
fn extract(xs: &[u8]) -> u8 { return 0; }
fn read() {
    let DATA = extract(&DATA);
}

fn check(xs: &[u8], ys: &[u64]) {
    assert xs.len() >= 0;
    assert ys.len() >= 0;
}

fn main() {}
MKT
check_full 6c4442c7313b44aa4735a825c363dc54826016908aedf7e0dbe03385c85baa51 \
    2 a0789dca168ca7b13a177b4fa4b438a9ef6aa59ba96ede387e662a4a48a41b8c
reject main::check 's/xs.len() >= 0/xs.len() <= 67108864/'

# Comments inside a module cannot introduce new frame headers or types.
cat > "$work/source" <<'MKT'
mod checks;
fn check(xs: &[u8], ys: &[u64]) {
    assert xs.len() >= 0;
    assert ys.len() >= 0;
}

fn main() {}

#file checks
pub fn is_valid(xs: &[u64]) -> bool {
    // #file f
    /* #spec other
       struct Item { wide: u128, }
       #[linear] #proof f */
    return xs.len() == 0;
}

#spec checks
pub fn is_valid(xs: &[u64]) -> bool
    ensures result == (xs.len() == 0);
example is_valid([]) admits true;
example is_valid([4]) forbids true;
MKT
check_full b0406bd13fec463831b88284367fe560f4c1ba3305fc6780a7dfd3ac44628f5d \
    7 d9a5810619d9e7bdb34455b62976040d035b8e4db8cab01b4bab8d840bbd8f36

# A named loan in another implementation widens the root and its examples.
cat > "$work/source" <<'MKT'
mod checks;
fn check(xs: &[u8], ys: &[u64]) {
    assert xs.len() >= 0;
    assert ys.len() >= 0;
}

fn main() {}

#file checks
const DATA: [u8; 1] = [5];
pub fn is_valid(xs: &[u8]) -> bool {
    return xs.len() == 0;
}

fn touch() {
    let empty = is_valid(&DATA);
}

#spec checks
pub fn is_valid(xs: &[u8]) -> bool
    ensures result == (xs.len() == 0);
example is_valid([]) admits true;
example is_valid([1]) forbids true;
MKT
check_full 203c4b00b99ba411316acd138474f75b8f34118fe1b85ab3d33aca845771856a \
    7 cb51997cd7ceefd1eb89aa287626a20b000e5fc7ac60275c0cc435f4b6d3a301
reject main::check 's/xs.len() >= 0/xs.len() <= 67108864/'

# A #file after #spec and #proof resumes executable code. Header text in a
# literal or comment does not change this decision.
cat > "$work/source" <<'MKT'
mod checks;
mod stage;
fn check(xs: &[u8], ys: &[u64]) {
    assert xs.len() >= 0;
    assert ys.len() >= 0;
}

fn main() {}

#file checks
pub fn is_valid(xs: &[u8]) -> bool {
    return xs.len() == 0;
}

#spec checks
pub fn is_valid(xs: &[u8]) -> bool
    ensures result == (xs.len() == 0);

example is_valid(b"#file fake") admits false;
example is_valid([]) forbids false;

#proof checks
// #file phantom
/* #spec stage */

#file stage
pub fn valid() -> bool {
    return true;
}

fn local(xs: &[u8]) {}

fn launch() {
    local(b"Y");
}

#spec stage
pub fn valid() -> bool
    ensures result;

example valid() admits true;
example valid() forbids false;
MKT
check_full 3e2a3c1ab64e89e2bfab5e4bf6db633f0dc0024e28c228ecc3fbcc61258d98db \
    12 4eed5e552ce27f405e83f2d3c532f3d276c6191f11bf22e3649f631a0944a2d5
reject main::check 's/ys.len() >= 0/ys.len() <= 65535/'

# Types are counted even when no code names them. A narrow premise
# here would incorrectly prove the assertion after the edit.
for declaration in \
    'struct Width { value: u128, }' \
    '#[linear]
struct Ticket { number: u64, }' \
    'enum Value { Empty, SomeValue(u64) }' \
    'struct Wrapper(u64);' \
    'struct Envelope { value: Result<u64, u8>, }' \
    'struct Envelope { value: (u64, u8), }' \
    'struct Envelope { value: Option<(u64, u8)>, }' \
    'struct Envelope { value: Box<u64>, }' \
    'const EMPTY: Option<(u64, u8)> = None;' \
    'struct Envelope { value: u8, } invariant |v| v.value <= 5'
do
    {
        printf '%s\n' "$declaration"
        cat <<'MKT'
fn check(xs: &[u8], ys: &[u64]) {
    assert xs.len() >= 0;
    assert ys.len() >= 0;
}

fn main() {}
MKT
    } > "$work/source"
    reject main::check 's/xs.len() >= 0/xs.len() <= 67108864/'
done

echo 'Matched 92 independently exported slice obligations across 23 programs, retained the archived inventory and rejected twenty changed claims in both modes.'
