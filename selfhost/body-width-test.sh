#!/bin/sh
# The three digests cover every ordered ID and statement, including
# declaration cast bounds. Generate each reference with S0's
# native_proof::audit::export_identity_inventory, then serialize
# definitions and each (id, statement) string with a trailing NUL.
set -eu
derive=$1
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-body-width.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C

matched() {
    "$derive" inventory-full "$1" > "$work/out"
    if command -v sha256sum >/dev/null 2>&1; then
        hash=$(sha256sum < "$work/out")
    else
        hash=$(shasum -a 256 < "$work/out")
    fi
    test "${hash%% *}" = "$2"
}
reject() {
    rc=0
    "$derive" inventory-full "$work/change" > "$work/out" 2> "$work/log" || rc=$?
    test "$rc" = 1
    test ! -s "$work/out"
    grep -Fq "$1" "$work/log"
}
cat > "$work/frame" <<'MKT'
mod bounds;
use bounds::within;

fn walk(data: &[u8], start: usize) {
    let mut spans: [u64; 2] = [1, 2];
    let read = within(&data, start, &mut spans);
    if read {
        let first = spans[0] as usize;
        let end = spans[1] as usize;
        assert start < first;
        assert first < end;
        assert end < data.len();
    }
}
fn main() {}

#file bounds
pub fn within(bytes: &[u8], p: usize, pair: &mut [u64; 2]) -> bool {
    let low = p as u64;
    let high = bytes.len() as u64;
    if low >= pair[0] || pair[0] >= pair[1] { return false; }
    return pair[1] < high;
}

#spec bounds
pub fn within(bytes: &[u8], p: usize, pair: &mut [u64; 2]) -> bool
    ensures result ==> p as u64 < pair[0] && pair[0] < pair[1] && pair[1] < bytes.len() as u64;
MKT
matched "$work/frame" 618ea51d6ecee7aa856e595d9fb1f305e42410d3f1a47332a0d7e65afdf17566

# Isolate each imported cast and drop only the assertion that needed it.
sed '/assert end < data.len()/d; s/ && pair\[1\] < bytes.len() as u64//' "$work/frame" > "$work/change"
matched "$work/change" 995379d0bbed8882aa246fd2dad0808dd7de9ca81831809f31f8d715d372fe1c
sed '/assert start < first/d; s/p as u64 < pair\[0\] && //' "$work/frame" > "$work/change"
matched "$work/change" ce485b03e895f39aba8ca051ed0de3c320d30be137e39e885e3ad640983e4a70

# usize shares a representation tag with u64. Check the formal's spelling.
for type in u64 u32 i64; do
    sed -e "s/p: usize/p: $type/" -e "s/, start, /, start as $type, /" "$work/frame" > "$work/change"
    reject 'Cannot translate body main::walk'
done
for edit in 's/p as u64/p as int as u64/' 's/p as u64/(p + 0) as u64/' \
    's/p as u64/bytes[0] as u64/' 's/len() as u64/len() as int as u64/'; do
    sed "/^    ensures /$edit" "$work/frame" > "$work/change"
    reject 'Cannot translate body main::walk'
done
# Each weaker guard now permits equality, violating a strict postcondition.
for edit in 's/low >= pair/low > pair/' 's/pair\[1\] < high/pair[1] <= high/'; do
    sed "$edit" "$work/frame" > "$work/change"
    reject 'Cannot establish bounds::within'
done
echo 'Matched 57 S0 statements for imported usize casts and rejected nine controls.'
