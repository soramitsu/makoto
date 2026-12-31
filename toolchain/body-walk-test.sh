#!/bin/sh
# The walk and 30-deep inventories come from verified S0 releases, exported
# with export_statement_syntax and makoto-claims extract.
set -eu
derive=$1
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-body-walk.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/block" <<'MKT'
fn walk(x: usize) -> usize {
    let mut rest = x;
    while rest > 0
        decreases rest
    {
        if rest == 1 { rest = 0; }
        else { rest = rest - 1; }
    }
    if x == 0 { return x; }
    assert rest == 0;
    return rest;
}
fn main() {}
MKT
matched() {
    "$derive" inventory-full "$1" > "$work/out"
    if command -v sha256sum >/dev/null 2>&1; then
        hash=$(sha256sum < "$work/out")
    else
        hash=$(shasum -a 256 < "$work/out")
    fi
    test "${hash%% *}" = "$2"
}
rejected() {
    rc=0
    "$derive" inventory-full "$1" > "$work/out" 2> "$work/log" || rc=$?
    test "$rc" = 1
    test ! -s "$work/out"
    grep -F "$2" "$work/log" > /dev/null
}
changed() {
    sed "$1" "$work/block" > "$work/change"
    rejected "$work/change" "Cannot establish main::walk#$2"
}
matched "$work/block" cf518569d0d2b854adb6160671e7f4f0fc4228381dc916f899ad8c4c8bbef2ec
changed 's/decreases rest/decreases x/' s1.termination.1
changed 's/rest = rest - 1/rest = rest - 3/' s6.overflow.1
changed 's/assert rest == 0/assert rest != 0/' s11.assert.1
changed 's/rest = 0/rest = 1/' s1.termination.1
changed 's/if x == 0 { return x; }/if x == 0 { return x; } else { rest = 1; }/' s12.assert.1

# Indexed bitwise updates use one checked index and the unsigned
# bitwise operator. The following read has its own bounds proof.
cat > "$work/indexed-or" <<'MKT'
mod sample;
fn main() {}

#file sample
pub fn mark(slots: &mut [u64; 4], i: usize, j: usize) -> u64 {
    if i >= 4 || j >= 4 { return 0; }
    slots[i] |= 512;
    return slots[j];
}

#spec sample
pub fn mark(slots: &mut [u64; 4], i: usize, j: usize) -> u64
    ensures i >= 4 ==> result == 0;
example mark([0u64;4] => [0u64;4], 4, 0) admits 0;
example mark([0u64;4] => [0u64;4], 4, 0) forbids 1;
MKT
matched "$work/indexed-or" d17925cd6f03b838fd0c8c742424a063940b052fd851e72d3eac19fc076d7df6
cp "$work/out" "$work/out-original"
sed 's/i >= 4 ||/i > 4 ||/' "$work/indexed-or" > "$work/change"
rejected "$work/change" 'Cannot establish sample::mark#s7.bounds.1'
sed 's/j >= 4/j > 4/' "$work/indexed-or" > "$work/change"
rejected "$work/change" 'Cannot establish sample::mark#s11.bounds.1'
sed 's/|= 512;/|= 513;/' "$work/indexed-or" > "$work/change"
"$derive" inventory-full "$work/change" > "$work/changed"
if cmp -s "$work/changed" "$work/out-original"; then exit 1; fi
echo 'Matched eight indexed bitwise statements and rejected two loose bounds.'

# The read after an unconditional update uses the written value only
# after proving both index bounds. The predicate excludes 1024 itself.
cat > "$work/update" <<'MKT'
mod sample;
fn main() {}

#file sample
pub fn record(data: &[u64], slot: &mut [u64; 1], ready: bool) -> bool {
    if data.len() != 1 || data[0] >= 1024 { return false; }
    slot[0] = data[0];
    return ready;
}

#spec sample
pub fn record(data: &[u64], slot: &mut [u64; 1], ready: bool) -> bool
    ensures result ==> slot[0] < 1024;
example record([3], [0u64; 1] => [3u64; 1], true) admits true;
example record([], [1024u64; 1] => [1024u64; 1], false) forbids true;
MKT
matched "$work/update" 75e49f5c0f7426a72f6784ea0053240bda208e23465a8100d69f4d5f370872a6
"$derive" replay-stream "$work/update" > "$work/stream"
echo 'makoto-stream-replay/1 10 sha256:1251f0f213d32c0d9004ed42ca89bbb5bc7a193110bfa9784bbf567a42a0ecab' | cmp - "$work/stream"
sed 's/data\[0\] >= 1024/data[0] > 1024/' "$work/update" > "$work/change"
rejected "$work/change" 'Cannot establish sample::record#s14.postcondition.1'
sed 's/slot\[0\] = data\[0\]/slot[0] = 1024/' "$work/update" > "$work/change"
rejected "$work/change" 'Cannot establish sample::record#s12.postcondition.1'
sed 's/slot\[0\] = data\[0\];/if !ready { slot[0] = data[0]; }/' "$work/update" > "$work/change"
rejected "$work/change" 'Cannot establish sample::record#s16.postcondition.1'
echo 'Matched ten S0 update statements and refused a loose bound, a wrong value and a guarded write.'

# A historical qualified-statements/2 pin may not opt in to this
# dispatch. Its 0.2 slice domain differs from the whole-source one.
cat > "$work/old.pin" <<'PIN'
makoto-qualified-statements/2
input b9e0cde38fed6b1cc67b75eb03e3603f9f6713952fe6eacb00e28f99563fa95a
statements 1cc8d77886914215473f52932d527ae21c8064c888323f12b8652bfb41bf6480
count 10
PIN
rc=0
"$derive" qualified "$work/update" "$work/old.pin" > "$work/out" 2> "$work/log" || rc=$?
test "$rc" = 1
test ! -s "$work/out"
sed 's/slot\[0\] = data\[0\];/slot[0] = data[0]; if slot[0] >= 1024 { return false; }/' "$work/update" > "$work/checked"
cat > "$work/checked.pin" <<'PIN'
makoto-qualified-statements/2
input fd0514a17b3fd773b6212377193e43f4514d7c4fe772a009d7f9245788e09539
statements d0cff385e989ce50c7d6e0ebb2d824d2f616674e162b80c7dad79d84f3df7397
count 12
PIN
"$derive" qualified "$work/checked" "$work/checked.pin" > "$work/out"
echo '12 qualified source obligations verified.' | cmp - "$work/out"

nested() {
    {
        echo 'fn nested(x: usize) -> usize {'
        i=0
        while [ "$i" -lt "$1" ]; do
            echo 'if x == 0 {'
            i=$((i + 1))
        done
        echo 'return x;'
        while [ "$i" -gt 0 ]; do
            echo '}'
            i=$((i - 1))
        done
        echo 'assert x == x;'
        echo 'return x;'
        echo '}'
        echo 'fn main() {}'
    } > "$work/nested"
}
nested 30
matched "$work/nested" 4c199551da5fcbd4881e42fae6e63ab1829b174ff137cebaf2ff2d51d45ab464

# These last two inputs exceed S0's expression nesting limit. Compare the
# standalone walker's prior limit of 48 blocks, including the outer block.
nested 47
matched "$work/nested" e36ef6ce63dc7dcae244c46bbc21ef3f1a47c7633ce3ccd4c39efcf0378f272f
nested 48
rejected "$work/nested" 'Cannot translate body main::nested'
echo 'Matched two S0 inventories, rejected five false claims and preserved the standalone depth limit.'

# With a mutable array and a vector, concrete old and current lengths
# must select different bindings and project the literal's elements.
# A direct usize length cast to u64 preserves every possible length.
cat > "$work/vector" <<'MKT'
mod sample;
fn main() {}

#file sample
pub fn fill(m: &mut [u64; 1], plan: &mut Vec<u8>) -> bool {
    if plan.len() != 0 { return false; }
    let ok = vec_try_reserve(&mut plan, 1);
    if !ok { return false; }
    vec_push(&mut plan, 7);
    return plan.len() > 0;
}

pub fn bound(xs: &[u8]) -> u64 { return xs.len() as u64; }

#spec sample
pub fn fill(m: &mut [u64; 1], plan: &mut Vec<u8>) -> bool uses alloc
    ensures result ==> old(plan).len() == 0
    ensures result ==> plan.len() > 0;
example fill([0u64; 1] => [0u64; 1], [] => [7]) admits true;
example fill([0u64; 1] => [0u64; 1], [] => []) forbids true;
example fill([0u64; 1] => [0u64; 1], [7] => [7]) forbids true;

pub fn bound(xs: &[u8]) -> u64
    ensures result <= xs.len() as u64;
example bound([2]) admits 1;
example bound([]) forbids 1;
MKT
matched "$work/vector" 131ee947fa814ee90e04dcfacff00362fa3472aec0c01e0ecd2582119de3fb42
"$derive" replay-stream "$work/vector" > "$work/stream"
echo 'makoto-stream-replay/1 20 sha256:bff2e0f09a2402e215a3409d205d891e87b2b1918aa9860343a239d5c9984d55' | cmp - "$work/stream"
sed 's/forbids true/admits true/' "$work/vector" > "$work/change"
rejected "$work/change" 'Cannot establish sample::@example2#d.example.2'
sed '/\[7\] => \[7\]/s/forbids true/admits true/' "$work/vector" > "$work/change"
rejected "$work/change" 'Cannot establish sample::@example3#d.example.2'
sed 's/\[2\]) admits 1/[2]) admits 2/' "$work/vector" > "$work/change"
rejected "$work/change" 'Cannot establish sample::@example4#d.example.2'
sed '/ensures result <=/s/as u64/as u32/' "$work/vector" > "$work/change"
rejected "$work/change" 'Cannot generate statement inventory.'
echo 'Matched 20 S0 vector and cast statements and rejected three false examples and a narrowing cast.'

# The source of an extend can itself be a whole borrowed byte vector.
# S0 projects its element list for both the append and the indexed
# postcondition. The destination length after the append uses its new
# binding. A short reservation or an index at len must not verify.
cat > "$work/extend" <<'MKT'
mod sample;
fn main() {}

#file sample
pub fn tail(xs: &mut Vec<u8>, dst: &mut Vec<u8>) -> bool {
    let room = vec_try_reserve(&mut dst, xs.len());
    if !room { return false; }
    vec_extend_from_slice(&mut dst, &xs);
    if xs.len() == 0 || dst.len() == 0 { return false; }
    return dst[dst.len()-1] == xs[xs.len()-1];
}

#spec sample
pub fn tail(xs: &mut Vec<u8>, dst: &mut Vec<u8>) -> bool uses alloc
    ensures result ==> dst.len() > 0 && xs.len() > 0 && dst[dst.len()-1] == xs[xs.len()-1];

example tail([7] => [7], [2] => [2, 7]) admits true;
example tail([9] => [9], [] => [8]) forbids true;
MKT
matched "$work/extend" 5fc9ce94ab1993afc1d7ec88f7dc88339fec399fe2635b8c6a0ee9d3ab785a26
"$derive" replay-stream "$work/extend" > "$work/stream"
echo 'makoto-stream-replay/1 14 sha256:ec989b3b4656cc0b6cd010808523cf440186b022903098e7ddec953538bd35f5' | cmp - "$work/stream"
sed '/vec_extend_from_slice/s/ &xs)/ \&dst)/' "$work/extend" > "$work/change"
rejected "$work/change" 'Cannot translate body sample::tail'
sed '/vec_extend_from_slice/s/ &xs)/ \&room)/' "$work/extend" > "$work/change"
rejected "$work/change" 'Cannot translate body sample::tail'
sed '/vec_try_reserve/s/xs.len()/0/' "$work/extend" > "$work/change"
rejected "$work/change" 'Cannot establish sample::tail#s5.precondition.1'
sed '/ensures/s/dst\[dst.len()-1\]/dst[dst.len()]/' "$work/extend" > "$work/change"
rejected "$work/change" 'Cannot establish sample::tail#d.spec_wf.1'
sed 's/forbids true/admits true/' "$work/extend" > "$work/change"
rejected "$work/change" 'Cannot establish sample::@example2#d.example.2'
echo 'Matched 14 S0 vector statements and refused five invalid extensions.'

# Compare both signed example paths with S0's export_identity_inventory.
# A narrow slice requires rebuilding the domain. A fixed array rebuilds
# the domain and the postcondition using its updated contents.
cat > "$work/signed" <<'MKT'
mod sample;
fn main() {}

#file sample
pub fn zero(x: i64, ys: &[u8]) -> bool { return x == 0; }
pub fn mark(x: i64, xs: &mut [u64; 1]) -> bool { xs[0] = 3; return x == 0; }

#spec sample
pub fn zero(x: i64, ys: &[u8]) -> bool
    ensures result ==> x == 0
    ensures !result ==> x != 0;
pub fn mark(x: i64, xs: &mut [u64; 1]) -> bool
    ensures result ==> x == 0
    ensures !result ==> x != 0
    ensures xs.len() > 0;

example zero(-9223372036854775808i64, [4]) admits false;
example zero(-1, [8]) forbids true;
example mark(-0i64, [0u64; 1] => [3u64; 1]) admits true;
example mark(-9223372036854775808, [0u64; 1] => [3u64; 1]) admits false;
example mark(9223372036854775807i64, [0u64; 1] => [3u64; 1]) forbids true;
MKT
matched "$work/signed" 70e9280b6c4ddd2ca8f03277c4351d08f45b43f15ee5e128dcebb99618cb0f9f
"$derive" replay-stream "$work/signed" > "$work/stream"
echo 'makoto-stream-replay/1 16 sha256:55b863823d565b728dd4e128bdc953bc0a7ddccba406501804d7e9397cf45fe2' | cmp - "$work/stream"
for change in 's/9223372036854775807i64/9223372036854775808i64/' \
              's/-9223372036854775808i64/-9223372036854775809i64/' \
              's/-9223372036854775808,/-9223372036854775809,/' \
              's/-9223372036854775808i64/-1u64/' 's/-0i64/-0u64/'; do
    sed "$change" "$work/signed" > "$work/change"
    rejected "$work/change" 'Cannot generate statement inventory.'
done
sed 's/-0i64/-1i64/' "$work/signed" > "$work/change"
rejected "$work/change" 'Cannot establish sample::@example3#d.example.2'
sed 's/-1, \[8\]/-0, [8]/' "$work/signed" > "$work/change"
rejected "$work/change" 'Cannot establish sample::@example2#d.example.2'
echo 'Matched 16 S0 signed statements and rejected seven invalid examples.'

# Array lengths use the post-call binding, including inside a cast.
# A read of old(ys)[0] from a vector projects its original elements.
cat > "$work/mutable" <<'MKT'
mod sample;
fn main() {}

#file sample
pub fn record(xs: &mut [u64; 1]) -> u64 { xs[0] = 3; return xs.len() as u64; }
pub fn check(xs: &mut [u64; 1], ys: &mut Vec<u8>) -> bool { xs[0] = 3; return true; }

#spec sample
pub fn record(xs: &mut [u64; 1]) -> u64 ensures result == xs.len() as u64;
pub fn check(xs: &mut [u64; 1], ys: &mut Vec<u8>) -> bool
    ensures result && (ys.len() > 0 && old(ys).len() > 0 ==> ys[0] == old(ys)[0]);

example record([0u64; 1] => [3u64; 1]) admits 1;
example record([0u64; 1] => [3u64; 1]) forbids 2;
example check([0u64; 1] => [3u64; 1], [7] => [7]) admits true;
example check([0u64; 1] => [3u64; 1], [7] => [7]) forbids false;
MKT
matched "$work/mutable" 4b9b31ef2697ba904096b607dcd1f9208d9928ea549182215bf79cd18e0acbfb
"$derive" replay-stream "$work/mutable" > "$work/stream"
echo 'makoto-stream-replay/1 16 sha256:5d2befea9fec45b8e9c0233a0a898f21437101c9e8402cbefef6c49ae00bcb95' | cmp - "$work/stream"
sed 's/admits 1/admits 2/' "$work/mutable" > "$work/change"
rejected "$work/change" 'Cannot establish sample::@example1#d.example.2'
sed 's/\[7\] => \[7\]/[7] => [8]/' "$work/mutable" > "$work/change"
rejected "$work/change" 'Cannot establish sample::@example3#d.example.2'
sed '/ensures result ==/s/as u64/as u32/' "$work/mutable" > "$work/change"
rejected "$work/change" 'Cannot generate statement inventory.'
sed 's/ys.len() > 0 \&\& old(ys).len() > 0/ys.len() > 0/' "$work/mutable" > "$work/change"
rejected "$work/change" 'Cannot establish sample::check#d.spec_wf.2'
echo 'Matched 16 S0 mutable array and vector statements and rejected four invalid variants.'

# The post-call vector in the forbidden example has a different length.
# Regenerate the cast bound and both uses of the entry-state length.
cat > "$work/old-length" <<'MKT'
mod sample;
fn main() {}

#file sample
pub fn count(xs: &mut Vec<u8>) -> u64 { return xs.len() as u64; }
pub fn record(xs: &mut [u64; 1]) -> u64 { xs[0] = 3; return xs.len() as u64; }

#spec sample
pub fn count(xs: &mut Vec<u8>) -> u64
    ensures result == old(xs).len() as u64
    ensures result == (old(xs).len() as u64) + 0;
pub fn record(xs: &mut [u64; 1]) -> u64 ensures result == old(xs).len() as u64;

example count([7,8] => [7,8]) admits 2;
example count([7,8] => [7]) forbids 1;
example record([0u64; 1] => [3u64; 1]) admits 1;
example record([0u64; 1] => [3u64; 1]) forbids 2;
MKT
matched "$work/old-length" c472afa4e1e8ad06eab213f29c858b9afd1f7793b4725066817fa58e1c85b78d
"$derive" replay-stream "$work/old-length" > "$work/stream"
echo 'makoto-stream-replay/1 17 sha256:9e808bbf25a24474c750a70f8a491e3f2625adc5410fa269a063132e3708dcc6' | cmp - "$work/stream"
for change in '/ensures/s/as u64/as u32/g' '/ensures/s/old(xs)/old(old(xs))/g' '/ensures/s/old(xs)/old(xs[0])/g'; do
    sed "$change" "$work/old-length" > "$work/change"
    rejected "$work/change" 'Cannot generate statement inventory.'
done
sed '/ensures/s/old(xs)/xs/g' "$work/old-length" > "$work/change"
rejected "$work/change" 'Cannot establish sample::@example2#d.example.2'
sed 's/admits 1/admits 0/' "$work/old-length" > "$work/change"
rejected "$work/change" 'Cannot establish sample::@example3#d.example.2'
sed '/ensures/s/+ 0/+ 1/' "$work/old-length" > "$work/change"
rejected "$work/change" 'Cannot establish sample::count#s2.postcondition.2'
echo 'Matched 17 S0 entry-state length statements and refused six invalid variants.'

# All three literals use the same bounded update lemma as a named
# stored value. The source must establish the write and read bounds.
cat > "$work/store" <<'MKT'
mod sample;
fn main() {}

#file sample
pub fn record(xs: &mut [u64; 1]) -> bool { xs[0] = 3; return true; }

#spec sample
pub fn record(xs: &mut [u64; 1]) -> bool
    ensures result && xs.len() > 0 && xs[0] == 3
    ensures result && old(xs)[0] == old(xs)[0] && xs[0] == 3;

example record([0u64; 1] => [3u64; 1]) admits true;
example record([0u64; 1] => [4u64; 1]) forbids true;
MKT
matched "$work/store" 4f1b9feb4a42c0d9fac0cf10686f23037efccfa7c5e82e0e658d351438f90e9a
"$derive" replay-stream "$work/store" > "$work/stream"
echo 'makoto-stream-replay/1 11 sha256:214d2af7b62e5cf1e4f2e6c92ea060ac4592348f13ea0da772b738a3d282f239' | cmp - "$work/stream"
sed 's/3/0/g' "$work/store" > "$work/change"
matched "$work/change" 225d266b1c5e75cfd92e683ebd707f21e8480c461061ecf107adc2007b5f8792
sed 's/3/64/g' "$work/store" > "$work/change"
matched "$work/change" 30590a479c14ed601e1abe646e775af9bb5cf70a718820ca3951c199c7c0afef
sed 's/3/65/g' "$work/store" > "$work/change"
rejected "$work/change" 'Cannot establish sample::record#s2.postcondition.1'
sed 's/xs\[0\] = 3/xs[0] = 4/' "$work/store" > "$work/change"
rejected "$work/change" 'Cannot establish sample::record#s2.postcondition.1'
sed 's/xs\[0\] = 3/xs[1] = 3/' "$work/store" > "$work/change"
rejected "$work/change" 'Cannot establish sample::record#s0.bounds.1'
sed 's/old(xs)\[0\]/old(xs)[1]/g' "$work/store" > "$work/change"
rejected "$work/change" 'Cannot establish sample::record#d.spec_wf.2'
sed 's/xs\[0\] = 3;/if xs[0] == 0 { xs[0] = 3; }/' "$work/store" > "$work/change"
rejected "$work/change" 'Cannot establish sample::record#s6.postcondition.1'
sed 's/\[4u64; 1\]/[3u64; 1]/' "$work/store" > "$work/change"
rejected "$work/change" 'Cannot establish sample::@example2#d.example.2'
rc=0
"$derive" inventory "$work/store" > "$work/out" 2> "$work/log" || rc=$?
test "$rc" = 1
test ! -s "$work/out"
grep -F 'Cannot generate statement inventory.' "$work/log" > /dev/null
echo 'Matched 33 S0 literal update statements and refused seven unsupported or invalid cases.'

# Compare full S0 inventories, including inferred lengths after escape decoding.
cat > "$work/bind" <<'MKT'
fn head(p: usize) -> u8 {
    let tag = b"\n\x7fA";
    assert tag.len() == 3;
    if p >= tag.len() { return 0; }
    return tag[p];
}

fn last() -> u8 {
    let bytes: [u8; 2] = b"xy";
    assert bytes.len() == 2;
    return bytes[1];
}

fn main() {

}
MKT
matched "$work/bind" 7a853fafd853b24ae768f8cbedb5ad9575b062c49e34bf0f208f5c16761877bc
sed 's/len() == 3/len() == 4/' "$work/bind" > "$work/change"
rejected "$work/change" 'Cannot establish main::head#s1.assert.1'
for rule in 's/u8; 2/u8; 1/' 's/u8; 2/u64; 2/' 's/x7fA/x7gA/'; do
    sed "$rule" "$work/bind" > "$work/change"
    rejected "$work/change" 'Cannot generate statement inventory.'
done
cat > "$work/bytes" <<'MKT'
fn escaped() -> u8 {
    let packet = b"\0\x80\xff\\\"";
    assert packet.len() == 5;
    return packet[4];
}

fn empty() -> usize {
    let array = b"";
    assert array.len() == 0;
    return array.len();
}

fn typed() -> u8 {
    let pair: [u8; 3] = b"\nxy";
    assert pair.len() == 3;
    return pair[2];
}

fn main() {}
MKT
matched "$work/bytes" 56cdf470c4514ad26e14e0f77c44ca95c05b16e8ea90d6bdd7c1295bdb903890
sed 's/packet\[4\]/packet[5]/' "$work/bytes" > "$work/change"
rejected "$work/change" 'Cannot establish main::escaped#s2.bounds.1'
echo 'Matched nine S0 byte literal binding statements and rejected five invalid variants.'

cat > "$work/product" <<'MKT'
fn twice(x: u64) -> u64 {
    if x > 9223372036854775807 { return 0; }
    let mut n = x;
    n *= 2;
    return n;
}

fn scale() -> u8 {
    let mut a: [u8; 2] = [3; 2];
    a[1] *= 4;
    return a[1];
}

fn powers(n: usize) -> u64 {
    let mut i: usize = 0;
    let mut weight: u64 = 1;
    while i < n
        decreases n - i
    {
        if weight > 72057594037927935 { return 0; }
        weight *= 256;
        i += 1;
    }
    return weight;
}

fn main() {}
MKT
matched "$work/product" e408d1b249d8cedc1a1f0220367994c9aaa86625520df154a9576a7b7eb41b25
sed 's/9223372036854775807/9223372036854775808/' "$work/product" > "$work/change"
rejected "$work/change" 'Cannot establish main::twice#s5.overflow.1'
sed 's/a\[1\] \*= 4/a[1] *= 90/' "$work/product" > "$work/change"
rejected "$work/change" 'Cannot establish main::scale#s3.overflow.1'
sed 's/72057594037927935/72057594037927936/' "$work/product" > "$work/change"
rejected "$work/change" 'Cannot establish main::powers#s8.overflow.1'
echo 'Matched seven S0 multiplication assignment statements and rejected three overflows.'

# Local names in earlier returning branches still count towards shadow
# numbering. The final reachable branch ends exactly at entry 1024.
history_fixture() {
    {
        echo 'fn history(group: usize) {'
        i=0
        while [ "$i" -lt 32 ]; do
            echo "    if group == $i {"
            j=0
            while [ "$j" -lt 32 ]; do
                echo "        let slot$j: u8 = 7;"
                j=$((j + 1))
            done
            if [ "$i" = 31 ]; then echo '        assert slot31 == 7;'; fi
            echo '        return;'
            echo '    }'
            i=$((i + 1))
        done
        echo '}'
        echo 'fn main() {}'
    } > "$1"
}
history_fixture "$work/history"
matched "$work/history" ed39244f3c34c0ff26a0e4b2845a0261792de8124b18ed02e3e855487f06921a
sed 's/assert slot31 == 7;/assert slot31 == 6;/' "$work/history" > "$work/change"
rejected "$work/change" 'Cannot establish main::history#s1119.assert.1'
sed 's/assert slot31 == 7;/let extra: u8 = 7; assert slot31 == 7;/' "$work/history" > "$work/change"
rejected "$work/change" 'Cannot generate statement inventory.'
echo 'Matched the 1024th local and rejected an invalid assertion and a 1025th binding.'

# The 4,096th declaration contains the only obligation. Adding empty
# functions leaves its statement unchanged. Check the last record,
# a changed assertion there, and refusal before any output on overflow.
catalog_fixture() {
    i=1
    while [ "$i" -lt 4096 ]; do
        printf 'fn slot%04d() {}\n' "$i"
        i=$((i+1))
    done
    echo 'fn main() { let n: u64 = 1; assert n == 1; }'
}
catalog_fixture > "$work/catalog"
matched "$work/catalog" d9f76730a8a32be9d079178773e7cb4b77ca6a2f575436ec804b2807f135484a
sed 's/assert n == 1;/assert n == 2;/' "$work/catalog" > "$work/change"
rejected "$work/change" 'Cannot establish main::main#s1.assert.1'
( echo 'fn extra() {}'; cat "$work/catalog" ) > "$work/change"
rejected "$work/change" 'Cannot generate statement inventory.'
echo 'Checked the last of 4,096 functions and rejected an invalid assertion and a 4,097th entry.'
