#!/bin/sh
# Test the byte reader independently of matrix reconstruction and replay.
set -eu
compiler=${1:?supply the path to the Makoto bootstrap compiler}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-witness.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

# Three independent expected values, each followed by LF, then exact evidence
# bytes up to EOF. Re-emit the decoded arrays to check every row in order.
cat > "$tmp/main.mkt" <<'MKT'
mod witness;
use witness::witness_weights;
use witness::witness_branch;

fn check_weights(s: &[u8], base: &[u8], goal: &[u8], id: &[u8]) -> u8 uses io {
    let mut pos: usize = witness_weights(&s, &base, &goal, &id);
    if pos >= s.len() { return 1; }
    if s[pos] != 91 { return 2; }
    print_str("[");
    let mut row: [u64; 129] = [0; 129];
    while pos < s.len()
        decreases s.len() - pos
    {
        let end: usize = witness_branch(&s, pos + 1, &mut row);
        if end <= pos || end >= s.len() || row[0] == 0 || row[0] > 128 { return 2; }
        print_str("[");
        let mut i: usize = 0;
        while i < row[0] as usize
            decreases (row[0] as usize) - i
        {
            if i > 0 { print_str(","); }
            i = i + 1;
            print_uint(row[i]);
        }
        print_str("]");
        if s[end] == 93 { print_str("]"); return 0; }
        if s[end] != 44 { return 2; }
        print_str(",");
        pos = end;
    }
    return 2;
}

fn line_end(s: &[u8], start: usize) -> usize {
    let mut i: usize = start;
    while i < s.len()
        decreases s.len() - i
    {
        if s[i] == 10 { return i; }
        i = i + 1;
    }
    return s.len();
}

fn packet(s: &[u8]) -> u8 uses io {
    let a: usize = line_end(&s, 0);
    if a >= s.len() { return 2; }
    let b: usize = line_end(&s, a + 1);
    if b >= s.len() { return 2; }
    let c: usize = line_end(&s, b + 1);
    if c >= s.len() { return 2; }
    return check_weights(&s[c + 1..s.len()], &s[0..a], &s[a + 1..b], &s[b + 1..c]);
}

fn main() -> u8 uses io, alloc {
    let mut data: Vec<u8> = vec_new();
    let mut left: usize = 2097408;
    while left > 0
        decreases left
    {
        left = left - 1;
        match read_byte() {
            Some(byte) => {
                let ok: bool = vec_try_reserve(&mut data, 1);
                if !ok { return 2; }
                vec_push(&mut data, byte);
            }
            None => { return packet(&data); }
        }
    }
    return 2;
}
MKT
cp "$here/tools/witness.mkt" "$here/tools/witness.spec.mkt" "$tmp/"
"$here/input.sh" "$tmp" witness > "$tmp/test.mkt"
"$compiler" < "$tmp/test.mkt" > "$tmp/test.c"
"${CC:-cc}" -std=c11 -O2 -Werror=return-type "$tmp/test.c" -o "$tmp/reader"

# Captured from makoto_seed.evidence/4489898b...380b. The expected bindings
# come from the corresponding Ofuda. No release files are needed to run it.
base=sha256:ea29ea675b91424f141440cb89f7823450de10415dae0543edfd2960f4a7557a
goal=sha256:526937c75f9f846b3e74620cd3f7ba3b3a865e3e445ccad12bea8b1f3d5267ff
id='main::main#s5.overflow.1'
prefix=$(printf '{"base":"%s","goal":"%s","id":"%s","profile":"makoto-linear/4","translation":"direct","weights":' "$base" "$goal" "$id")
weights='[[0,0,0,0,0,0,1,0,1],[0,0,0,0,1,0,0,0,0,1]]'
witness="$prefix$weights}"

check() {
    printf '%s\n%s\n%s\n%s' "${4:-$base}" "${5:-$goal}" "${6:-$id}" "$2" > "$tmp/in"
    status=0
    "$tmp/reader" < "$tmp/in" > "$tmp/out" || status=$?
    if [ -n "$3" ]; then
        printf '%s' "$3" > "$tmp/expected"
        [ "$status" -eq 0 ] && cmp "$tmp/out" "$tmp/expected" && return 0
    else
        [ "$status" -eq 1 ] && [ ! -s "$tmp/out" ] && return 0
    fi
    echo "Unexpected witness reader result for $1 (status $status)" >&2
    exit 1
}

check captured "$witness" "$weights"
check wrong-base "$witness" '' "$goal"
check wrong-goal "$witness" '' "$base" "$base"
check wrong-id "$witness" '' "$base" "$goal" 'main::main#s5.overflow.2'
check whitespace " $witness" ''
check trailing "$witness " ''
check truncated "${witness%?}" ''
check profile "$(printf %s "$witness" | sed 's|linear/4|linear/3|')" ''
check translation "$(printf %s "$witness" | sed 's/direct/bounds/')" ''
check prepared "$(printf %s "$witness" | sed 's/"profile"/"prepared":true,"profile"/')" ''
check duplicate "$(printf %s "$witness" | sed 's/"weights":/"weights":[[1]],"weights":/')" ''
for malformed in '[]' '[1]' '[[]]' '[[0,0]]' '[[1],[]]' '[[1,]]' '[[1],]' '[[ 1]]' \
    '[[01]]' '[[+1]]' '[[-1]]' '[[1.0]]' '[[1e0]]' '[[9223372036854775808]]' '[[18446744073709551615]]' '[[18446744073709551616]]'
do
    check "$malformed" "$prefix$malformed}" ''
done
wide='[[0,9223372036854775807]]'
check maximum "$prefix$wide}" "$wide"
rows=$(awk 'BEGIN {for(i=1;i<=128;i++)printf "%s1", (i==1?"":",")}')
branches=$(awk 'BEGIN {for(i=1;i<=128;i++)printf "%s[1]", (i==1?"":",")}')
check rows "${prefix}[[$rows]]}" "[[$rows]]"
check branches "${prefix}[$branches]}" "[$branches]"
check too-many-rows "${prefix}[[$rows,1]]}" ''
check too-many-branches "${prefix}[$branches,[1]]}" ''
echo 'Direct witness reader checks passed'
