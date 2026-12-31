#!/bin/sh
# Fixed usize arguments and optional results retain their elements and width.
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-index-option.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Optional index arrays failed ($1)" >&2; exit 1; }
cat > "$tmp/indices" <<'MKT'
fn locate(i: usize, limit: usize) -> Option<usize>
    requires i <= 16
{
    if i > limit { return None; }
    Some(i + 1)
}
fn locate_words(words: usize, limit: usize) -> Option<[usize; 17]>
    requires words <= 16
    ensures match result { Some(row) => row[0] == 1, None => words > limit }
{
    let mut offsets = [0usize; 17];
    let mut i: usize = 0;
    while i <= words
        invariant i <= words + 1
        decreases words + 1 - i
    {
        offsets[i] = match locate(i, limit) {
            Some(n) => n,
            None => { return None; }
        };
        i += 1;
    }
    Some(offsets)
}
fn take(words: usize, limit: usize, active: bool) -> usize
    requires words <= 16
{
    let mut offsets = [0usize; 17];
    if active {
        offsets = match locate_words(words, limit) {
            Some(v) => v,
            None => { return 77; }
        };
    }
    offsets[words]
}
fn main() uses io {
    print_uint(take(16, 16, true) as u64);
    print_uint(take(16, 15, true) as u64);
    print_uint(take(0, 0, false) as u64);
    print_uint(take(0, 0, true) as u64);
}
MKT
cat > "$tmp/copy" <<'MKT'
fn indices(ok: bool) -> Option<[usize; 2]> {
    if !ok { return None; }
    Some([7usize, 9usize])
}
fn test(ok: bool) -> usize {
    let optional: Option<[usize; 2]> = indices(ok);
    let mut row: [usize; 2] = match optional {
        Some(v) => v,
        None => [3usize; 2],
    };
    row[0] = 2;
    let index: usize = match optional {
        Some(v) => v[0],
        None => 1,
    };
    row[0] + row[1] + index
}
fn main() uses io {
    print_uint(test(true) as u64);
    print_uint(test(false) as u64);
}
MKT
cat > "$tmp/spec" <<'MKT'
mod tables;
fn main(){}
#file tables
pub fn pair(ok: bool) -> Option<[usize; 2]> {
    if ok { return Some([7usize, 9usize]); }
    None
}
#spec tables
pub fn pair(ok: bool) -> Option<[usize; 2]>
    ensures match result {
        Some(v) => ok && v[0] == 7 && v[1] == 9,
        None => !ok,
    };
example pair(true) == Some([7usize, 9usize]);
example pair(true) != Some([7usize; 2]);
example pair(false) == None;
example pair(true) != None;
MKT
cat > "$tmp/argument" <<'MKT'
mod sizes;
fn main() {
    let mut widths: [usize; 2] = [1, 42];
    let saved = sizes::last(widths);
    widths[1] = 37;
    assert saved == 42 && sizes::last(widths) == 37;
    let flags: [u8; 2] = [1, 1];
    assert sizes::finish(b"abc", flags, widths) == 37;
    assert sizes::finish(b"", flags, widths) == 0;
}
#file sizes
fn item(parts: [usize; 2]) -> usize {
    return parts[1];
}
pub fn last(lens: [usize; 2]) -> usize {
    return item(lens);
}
pub fn finish(data: &[u8], flags: [u8; 2], lens: [usize; 2]) -> usize {
    if data.len() == 0 || flags[1] == 0 { return 0; }
    return lens[1];
}
#spec sizes
pub fn last(lens: [usize; 2]) -> usize
    ensures result == lens[1];
example last([1usize, 42]) == 42;
example last([1usize, 42]) != 1;
pub fn finish(data: &[u8], flags: [u8; 2], lens: [usize; 2]) -> usize
    ensures data.len() > 0 && flags[1] != 0 ==> result == lens[1]
    ensures data.len() == 0 || flags[1] == 0 ==> result == 0;
example finish(b"abc", [1u8, 1], [1usize, 7]) == 7;
example finish(b"abc", [1u8, 0], [1usize, 7]) != 7;
MKT
build() {
    "$1" < "$tmp/$2" > "$tmp/client.c" || fail "compile $2"
    shift 2
    set -- -std=c11 -pthread -Werror=return-type "$@"
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/client.c" -o "$tmp/client"
}
change() {
    sed "$2" "$tmp/$1" > "$tmp/mutant"
    if cmp -s "$tmp/$1" "$tmp/mutant"; then fail "missing $2"; fi
}
reject() {
    change "$2" "$3"
    rc=0
    "$1" < "$tmp/mutant" > "$tmp/bad.c" 2> "$tmp/error" || rc=$?
    [ "$rc" -eq 1 ] || fail "accepted $2 $3"
}
trap_bad() {
    change "$2" "$3"
    if [ "$2" = spec ] || [ "$2" = argument ]; then
        build "$1" mutant -DMAKOTO_TEST
    else
        build "$1" mutant
    fi
    rc=0
    "$tmp/client" > "$tmp/out" 2> "$tmp/error" || rc=$?
    [ "$rc" -eq 101 ] || fail "expected trap $2 $3"
}
for tool in "$regular" "$checked"; do
    build "$tool" argument
    "$tmp/client" || fail argument
    build "$tool" argument -DMAKOTO_TEST
    "$tmp/client" || fail "argument examples"
    if [ "$tool" = "$checked" ]; then
        [ "$(grep -c '^m_bool admitted=1;' "$tmp/client.c")" -eq 4 ] || fail "argument example count"
    fi
    reject "$tool" argument 's/widths: \[usize; 2\]/widths: [u64; 2]/'
    reject "$tool" argument 's/widths: \[usize; 2\] = \[1, 42\]/widths: [usize; 3] = [1, 42, 0]/'
    reject "$tool" argument 's/parts: \[usize; 2\]/parts: [usize; 3]/'
    reject "$tool" argument 's/return parts\[1\]/parts[1] = 0; return parts[1]/'
    build "$tool" indices
    out=$("$tmp/client") || fail run
    [ "$out" = 177701 ] || fail "indices $out"
    build "$tool" copy
    out=$("$tmp/client") || fail copy
    [ "$out" = 186 ] || fail "copied $out"
    build "$tool" spec -DMAKOTO_TEST
    if [ "$tool" = "$checked" ]; then
        [ "$(grep -c '^m_bool admitted=1;' "$tmp/client.c")" -eq 4 ] || fail "example count"
    fi
    "$tmp/client" || fail examples
    reject "$tool" indices 's/Option<\[usize; 17\]>/Option<[usize; 16]>/'
    reject "$tool" indices 's/Option<\[usize; 17\]>/Option<[u64; 17]>/'
    reject "$tool" indices 's/Option<\[usize; 17\]>/Option<[usize; 65536]>/'
    reject "$tool" indices '/^fn take/,/^}/s/let mut offsets/let offsets/'
    reject "$tool" indices '/^fn take/,/^}/s/0usize; 17/0usize; 16/'
    reject "$tool" indices '/^fn take/,/^}/s/0usize; 17/0u64; 17/'
    reject "$tool" indices 's/Option<\[usize; 17\]>/Option<\&[usize; 17]>/'
    reject "$tool" indices 's/Option<\[usize; 17\]>/Option<[usize]>/'
    reject "$tool" indices 's/Some(offsets)/Some(\&offsets)/'
    reject "$tool" copy 's/3usize; 2/3usize; 1/'
    reject "$tool" copy 's/3usize; 2/3u64; 2/'
    reject "$tool" copy 's/row: \[usize; 2\]/row: [usize; 3]/'
    reject "$tool" copy 's/Option<\[usize; 2\]> =/Option<[u64; 2]> =/'
    trap_bad "$tool" copy 's/row\[0\] = 2/row[2] = 2/'
done
reject "$checked" argument 's/last(\[1usize, 42\])/last([1usize])/'
reject "$checked" argument 's/last(\[1usize, 42\])/last([1u64, 42])/'
trap_bad "$checked" argument 's/== 42;/== 41;/'
reject "$checked" argument 's/\[1u8, 1\]/[1u8]/'
reject "$checked" argument 's/\[1usize, 7\]/[1u64, 7]/'
trap_bad "$checked" argument 's/== 7;/== 6;/'
trap_bad "$checked" argument 's/!= 7;/!= 0;/'
reject "$checked" spec 's/== Some(\[7usize, 9usize\])/== Some([7usize, 9u64])/'
reject "$checked" spec 's/!= Some(\[7usize; 2\])/!= Some([7usize; 3])/'
trap_bad "$checked" indices 's/row\[0\] == 1/row[0] == 2/'
trap_bad "$checked" indices 's/words > limit/words < limit/'
trap_bad "$checked" spec 's/== Some(\[7usize, 9usize\])/== Some([7usize, 8usize])/'
trap_bad "$checked" spec 's/!= Some(\[7usize; 2\])/!= Some([7usize, 9usize])/'
echo 'Fixed usize arguments, optional returns, extracted copies, match assignments, examples and refusals passed.'
