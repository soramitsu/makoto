#!/bin/sh
# Independent S0 exports cover every definition, ordered ID and claim.
set -eu
if [ "$#" != 2 ]; then echo "usage: $0 DERIVE DRIVER" >&2; exit 2; fi
derive=$1
driver=$2
export LC_ALL=C
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-archive-v28.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
candidate=source-archive-candidate-v28
source=source-archive-v28
lock=$work/lock
pin=$work/pin
check() {
    expected=$1
    shift
    rc=0
    "$derive" "$@" > "$work/out" 2> "$work/err" || rc=$?
    if [ "$rc" != "$expected" ]; then
        cat "$work/out" "$work/err" >&2
        echo "Expected $expected, got $rc for $*" >&2
        exit 1
    fi
    if [ "$rc" = 1 ] || [ "$rc" = 2 ] || { [ "$rc" = 3 ] && [ "$1" = "$candidate" ]; }; then
        test ! -s "$work/out"
    fi
}
reference() {
    printf 'makoto-source-archive/28 archive-coverage-v193 sha256:%s sha256:%s %s\n' "$1" "$2" "$3" > "$pin"
}
incomplete() {
    "$driver" lock "$pkg" > "$lock"
    check 3 "$candidate" "$pkg" "$lock"
    grep -Fxq "open $1" "$work/err"
    check 3 "$source" "$pkg" "$pin"
    grep -Fxq "open $1" "$work/out"
    grep -q "^total $2 .* open [1-9]" "$work/out"
}
accepted() {
    "$driver" lock "$pkg" > "$lock"
    check 0 "$candidate" "$pkg" "$lock"
    cmp "$pin" "$work/out"
    check 0 "$source" "$pkg" "$pin"
    grep -q "^total $1 .* open 0$" "$work/out"
}
refused() {
    "$driver" lock "$pkg" > "$work/changed"
    check 1 "$candidate" "$pkg" "$work/changed"
}
pkg=$work/tables
mkdir -p "$pkg/src"
cat > "$pkg/Kamotsu.toml" <<'SOURCE'
[package]
name = "binding_scope"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.1.0"

[library]
modules = ["sample", "table"]
SOURCE
cat > "$pkg/src/sample.spec.mkt" <<'SOURCE'
pub fn bumped(x: u8) -> u8
    requires x <= 254
    ensures result == x + 1;
example bumped(3) == 4;
example bumped(4) != 4;
SOURCE
cat > "$pkg/src/sample.mkt" <<'SOURCE'
pub fn bumped(x: u8) -> u8 {
    x + 1
}

fn selected(i: usize) -> u8
    requires i < 3
    ensures result <= 255
{
    table::DATA[i]
}

fn selected_more(i: usize) -> u16
    requires i < 2
    ensures result <= 65535
{
    table::MORE[i]
}
SOURCE
cat > "$pkg/src/table.mkt" <<'SOURCE'
pub const DATA: [u8; 3] = [1u8, 2, 3];
pub const MORE: [u16; 2] = [4u16, 5];
SOURCE
reference 790e6830143c64599e4fb89767491291790234762e7310c24a66a2451404a1aa \
    a0e92bbb5d1d86fe608e8aff68acbb9e78aad6669913cdd9b581924ea9f85986 12
accepted 12
check 1 source-archive-candidate-v27 "$pkg" "$lock"
check 1 "$source" "$pkg" "$lock"
check 2 "$candidate" "$pkg" "$lock" --build

# A module without a companion can only supply public fixed arrays
# of checked literals. No private, duplicate or ill-typed constants.
table=$pkg/src/table.mkt
body=$pkg/src/sample.mkt
spec=$pkg/src/sample.spec.mkt
cp "$table" "$work/data"
cp "$body" "$work/body"
cp "$spec" "$work/spec"
for edit in '1p' '1s/pub const/const/' 's/1u8/1u16/' 's/2, 3/256, 3/' \
    's/2, 3/2/' 's/2, 3/2, 3, 4/' 's/4u16, 5/4u16, 65536/'; do
    sed "$edit" "$work/data" > "$table"
    refused
done
cp "$work/data" "$table"
echo 'fn extra() {}' >> "$table"
refused
cp "$work/data" "$table"
for edit in 's/table::MORE/unknown::MORE/' 's/table::MORE/table::OTHER/'; do
    sed "$edit" "$work/body" > "$body"
    refused
done
cp "$work/body" "$body"

# The same reference in a spec cannot expose an implementation symbol.
cat >> "$spec" <<'SOURCE'

spec fn sample_data(i: usize) -> int
    requires i < 2
{
    table::MORE[i] as int
}
SOURCE
refused
cp "$work/spec" "$spec"

# Changing just the table changes its source pin and the read premises.
sed 's/1u8, 2, 3/1u8, 3, 2/' "$work/data" > "$table"
check 1 "$candidate" "$pkg" "$lock"
check 1 "$source" "$pkg" "$pin"
reference 5a3324dffad9969ffa114efc0373ed26288f455cb60f2e21fc73bdfc49cca2d8 \
    ff58a45825a96f09ca177577174d5e1a4c279f87736bc9dd9f68ec4886897eb2 12
accepted 12
cp "$work/data" "$table"
sed 's/requires i < 3/requires i <= 3/' "$work/body" > "$body"
reference 8c33dcf2430acf2201d1bee57e026293c3bca8b99a81096553c30fdd7f4c7aee \
    9957ecf425a2566f1a60f761b21b17b3a8621314524559989fbceb8d4af47308 12
incomplete 'sample::selected#s1.bounds.1' 12
sed 's/requires i < 2/requires i <= 2/' "$work/body" > "$body"
reference c4e58e6860266dac514d70d643d505564e3ca83c7bf39f78c1ea3096d4160271 \
    6b5a478406107ed4af363cf1bac4e09b61e971cae864da34512d06a1ad8eaac8 12
incomplete 'sample::selected_more#s1.bounds.1' 12
sed 's/ensures result <= 255/ensures result < 2/' "$work/body" > "$body"
reference d8b5cd6e5bbec5511e8c8f779a3ab5a08e0bea96db229feeb7c5a5ee04ca0ce2 \
    8488341cc089d58b93166bf322ba1353aa542b5093007f35de9da19be5213627 12
incomplete 'sample::selected#s3.postcondition.1' 12

# Nested records in an optional payload carry the fixed lengths of all
# fields. Both declarations must explicitly implement Copy.
cp "$work/body" "$body"
cat >> "$pkg/src/sample.spec.mkt" <<'SOURCE'

#[derive(Copy)]
pub struct Row { data: [u8; 3], }
#[derive(Copy)]
pub struct Window { row: Row, other: Row, }
SOURCE
cat >> "$pkg/src/sample.mkt" <<'SOURCE'

fn read_window(value: Option<Window>) -> u8
    ensures result <= 255
{
    0u8
}
SOURCE
reference 86dd7ab5ee9a34c304b9d9baaeafc62ce02746d82200119a4ca73d797c95f6d6 \
    caba652ae238826776085ebc8016a5da65451ea90cb575f9ec9934e4c512e9c6 13
accepted 13
cp "$spec" "$work/nested"
cp "$body" "$work/window"
sed '/^#\[derive(Copy)\]/d' "$work/nested" > "$spec"
refused
sed 's/row: Row/row: Missing/' "$work/nested" > "$spec"
refused
cp "$work/nested" "$spec"
sed '/^fn read_window/,$s/ensures result <= 255/ensures result > 0/' "$work/window" > "$body"
reference 65cac07cb65d49072b2dafffcf388804786a6be5d2c61f1a9ff86e772a020b73 \
    a456e691db757eb8e56a0891853db7dd3d0810074b072281723482d42d5cbc70 13
incomplete 'sample::read_window#s0.postcondition.1' 13
cp "$work/window" "$body"
cat >> "$body" <<'SOURCE'

fn width(data: [u8; 3]) -> u8
    ensures result <= 255
{
    if data == [0u8; 3] { 1u8 } else { 2u8 }
}
SOURCE
reference 12947801e798094ab319d34421ea4d93f7a2cb962d5612d4f5379f37e60f041f \
    98bce78a93e8167f7e49e0eceb27d3d5d63bb7de7529147c6b09186153189ef4 14
accepted 14
cp "$body" "$work/equal"
for rhs in '0u8; 4' '0u16; 3' '256u8; 3'; do
    sed "s/\[0u8; 3\]/[$rhs]/" "$work/equal" > "$body"
    refused
done
sed '/^fn width/,$s/ensures result <= 255/ensures result == 1/' "$work/equal" > "$body"
reference 104740bb66db37a52aaf76e0ceb53cc58c6a6d09a9c61e7bd5e141c86841d972 \
    4bfd63eb574392ad27c62ae10317dbfdc4704b60ba1c9b0c29b1c56e0ef0ee76 14
incomplete 'sample::width#s5.postcondition.1' 14
cp "$work/equal" "$body"
cat >> "$body" <<'SOURCE'

fn wrap(data: [u64; 3]) -> Option<[u64; 3]>
    ensures match result {
        Some(bytes) => bytes.len() == 3,
        None => false,
    }
{
    Some(data)
}
SOURCE
reference cdc97c167a6bd671ec58978e932ff42e5aeea6f2f16b551cb268e5796a4654c5 \
    e5ab5412f1287234c81ab684b8791dce96776945df6488fefa5e87d64692faca 15
accepted 15
cp "$body" "$work/opt"
for edit in 's/Option<\[u64; 3\]>/Option<[u64; 2]>/' \
    's/Option<\[u64; 3\]>/Option<[u16; 3]>/' \
    's/Some(data)/Some([1u64, 2])/' 's/Some(data)/Some([0u64; 4])/' \
    's/Some(data)/Some(([0u64; 4]))/' \
    's/Some(data)/let item: [u64; 3] = [0u64; 4]; Some(item)/'; do
    sed "$edit" "$work/opt" > "$body"
    refused
done
sed 's/bytes.len() == 3/bytes.len() == 2/' "$work/opt" > "$body"
reference 0afaac6211a4ac546ee507f8367e719f609ac9e12c11eceaab834196d1cf39a7 \
    b84a5e12c06d057099d69799783e1680c873e0dfe4ffb45ae0e4915f7952e59f 15
incomplete 'sample::wrap#s1.postcondition.1' 15

# Infer the width from the first local, still checking both operands
# and later entries against it.
cp "$work/opt" "$body"
cat >> "$body" <<'SOURCE'

fn fields(bits: u16, mask: u16) -> u16
    ensures result <= 65535
{
    let entries = [bits & mask, bits >> 1, 0];
    entries[0]
}
SOURCE
reference 43d849c20bf8cedd1fe3593dcc85ded24ad208006393c62fae8618ac220bda05 \
    db960c5828625538084b63eadf311cd25588ad856624c1cc40aa437fce3748c6 18
accepted 18
cp "$body" "$work/heads"
for edit in 's/mask: u16/mask: u8/' 's/bits >> 1, 0/bits >> 1, 0u8/' \
    's/bits & mask/bits \& missing/'; do
    sed "$edit" "$work/heads" > "$body"
    refused
done
sed 's/entries\[0\]/entries[3]/' "$work/heads" > "$body"
reference d5cf27b7bd6b6324b7460e68d6c2a575484761906393c935bab41cf5c62c28ed \
    dedd39c9a7b2d87b0aafef368d168fca5b37135ddd08236c1da778287a7901fb 18
incomplete 'sample::fields#s3.bounds.1' 18
sed '/^fn fields/,$s/result <= 65535/result == 0/' "$work/heads" > "$body"
reference 8cd7d4b6eb9fc8d389ddd581c4c351e0a8345d34c53db73079514e78bb55adad \
    9dd61c1b5cf8c7a556d9922c2898a748412b32f91ba0e42a281b4228d9a7d863 18
incomplete 'sample::fields#s5.postcondition.1' 18

# Both updates reference the same old binder. The output gets a
# single new version and the unmodified sibling remains in the term.
cp "$work/heads" "$body"
cat >> "$body" <<'SOURCE'

fn assign(frame: Window, data: [u8; 3]) -> Window
    ensures result.row.data.len() == 3
{
    let mut out = frame;
    out.row.data = data;
    out
}
SOURCE
reference 1ac77e2c4a8846c2923164f358550f9a894e6e4a28c2c7ae04af6bc74088ae36 \
    ae3fc5e39ba5a4997bd9c5217d1517b915f134b5ba01f47fc5c61fef67c332ef 19
accepted 19
cp "$body" "$work/write"
for edit in 's/let mut out/let out/' 's/out.row.data =/out.row.unknown =/' \
    's/out.row.data =/out.missing.data =/' 's/out.row.data =/out.row.data +=/' \
    '/^fn assign/s/\[u8; 3\]/[u8; 2]/' '/^fn assign/s/\[u8; 3\]/[u16; 3]/' \
    's/out.row.data = data/out.row.data = [0u8; 2]/'; do
    sed "$edit" "$work/write" > "$body"
    refused
done
sed 's/result.row.data.len() == 3/result.row.data.len() == 2/' "$work/write" > "$body"
reference 22f81448ee45488cb2cab9aed421a6fa401557fad2a51e5251b55dbb5e4c27fb \
    0a92c63df5d4cdadad8860a362ad9b5ec47416b0ede00e6592ff6558195c37f9 19
incomplete 'sample::assign#s2.postcondition.1' 19

# Mutating the caller's exclusive binding also has a single write
# after the value-producing call. A shared argument cannot be written.
cp "$work/write" "$body"
cat >> "$spec" <<'SOURCE'

pub struct Pair { first: Window, second: Window, complete: bool, }
SOURCE
cat >> "$body" <<'SOURCE'

fn set(frame: &mut Window, data: [u8; 3])
    ensures frame.other.data.len() == 3
{
    frame.other.data = data;
}

fn replace(pair: &mut Pair, next_value: Row)
    ensures pair.first.row.data.len() == 3
{
    pair.first.row = copy_row(next_value);
}

fn copy_row(data: Row) -> Row
    ensures result == data
{
    data
}
SOURCE
reference af752e17634b005972adbbfbad8989e34072c689c89134c7ae97e49506f31c94 \
    ec17686464de48917cc69489f9cfe471f235e0a1ab197111d33291e15149ac24 22
accepted 22
cp "$body" "$work/call"
for edit in 's/frame: &mut Window/frame: \&Window/' 's/frame: &mut Window/frame: Window/' \
    's/pair: &mut Pair/pair: \&Pair/' 's/pair.first.row = copy_row(next_value)/pair.first.row = pair.second/'; do
    sed "$edit" "$work/call" > "$body"
    refused
done
sed 's/pair.first.row.data.len() == 3/pair.first.row.data.len() == 2/' "$work/call" > "$body"
reference bcfdad20c0b885d50fa2974a3e6e5bfc8e8ded5defb28d23ccca1a5cb81b9b95 \
    94dfcf19c52d22494232ad9ea68ec79d25b5d896d49dd9309b46e4cbf1ce564d 22
incomplete 'sample::replace#s2.postcondition.1' 22

# A 64-bit machine index and a u64 have different source types.
cp "$work/nested" "$spec"
for edit in 's/data: \[u64; 3\]/data: [usize; 3]/' \
    's/Some(data)/Some([1usize; 3])/' 's/Some(data)/Some([1u64, 2usize, 3])/' \
    's/Some(data)/let item: [u64; 3] = [1usize; 3]; Some(item)/' \
    's/Some(data)/let item: usize = 1; Some([item, 2, 3])/'; do
    sed "$edit" "$work/opt" > "$body"
    refused
done

# The first qualified indexed read supplies the element sort. Each
# read still gets its own bounds claim.
cat >> "$spec" <<'SOURCE'

pub struct Pair { first: Window, second: Window, complete: bool, }
SOURCE
cp "$work/call" "$body"
cat >> "$body" <<'SOURCE'

fn gather(i: usize) -> u8
    requires i < 3
    ensures result <= 255
{
    let cells = [table::DATA[i], table::DATA[1], 0];
    cells[0]
}
SOURCE
reference de751eddab166e87542cc81e9e5da7d6a4e7e85d8d670f7b7084778a30291585 \
    2392b6c6f88436e4fc1e5d7b9f94df8b3ab19eb3b5ca6053693d4a05cc4a03a0 26
accepted 26
cp "$body" "$work/indexed"
for edit in '/^fn gather/,$s/table::DATA\[i\]/table::MISSING[i]/' \
    '/^fn gather/,$s/table::DATA\[i\]/table::DATA[absent]/' \
    's/table::DATA\[1\]/table::MORE[1]/'; do
    sed "$edit" "$work/indexed" > "$body"
    refused
done
sed 's/table::DATA\[1\]/table::DATA[3]/' "$work/indexed" > "$body"
reference a3a5ca22bfa0903e23aa264f728393abf00c520088a5846bfa883fef9208d3bf \
    cc50a5738ccaf94044cad5d8050dc4e0a0d66cf2803ba741b30287d0b7dafed6 26
incomplete 'sample::gather#s4.bounds.1' 26
sed '/^fn gather/,$s/result <= 255/result == 0/' "$work/indexed" > "$body"
reference 923f6f44b80a80968114cd9edb4926c295dcdf5dd14ec78bd0e583add396b3b8 \
    e8a12d3be003910174651f86b7a71017650cb8f1ed3f7134e1cbd98a1bb2f584 26
incomplete 'sample::gather#s9.postcondition.1' 26
echo 'Implementation-only tables, optional arrays, inferred lists and nested writes passed.'
