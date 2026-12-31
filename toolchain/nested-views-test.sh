#!/bin/sh
# i and r are inner calls. v, f and s are outer calls. A separator
# identifies each call shape so equal counts cannot hide a reordering.
set -eu
test "$#" -gt 0
ulimit -c 0
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-nested-views.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/source" <<'MKT'
fn position(hits: &mut [u8], kind: u8) -> Option<usize> uses io {
    print_str("i");
    hits[0] += 1;
    if kind == 0 { return None; }
    Some((kind-1) as usize)
}
fn visit(bytes: &[u8], label: &[u8], at: usize) -> Option<()> uses io {
    print_str("v");
    if at >= bytes.len() || label.len() != 1 || bytes[at] != label[0] { return None; }
    Some(())
}
fn simple(bytes: &[u8], at: usize) -> Option<()> uses io {
    print_str("s");
    if at >= bytes.len() { return None; }
    Some(())
}
fn flag(bytes: &[u8], label: &[u8], at: usize) -> Option<bool> uses io {
    print_str("f");
    if at >= bytes.len() || label.len() == 0 { return None; }
    Some(bytes[at] == label[0])
}
fn same(bytes: &[u8]) -> Option<usize> uses io {
    print_str("r");
    if bytes.len() == 0 { return None; }
    Some(0)
}
fn direct(bytes: &[u8], hits: &mut [u8], kind: u8) -> Option<bool> uses io,alloc {
    let mut scratch: Vec<u8> = vec_new();
    if !vec_try_reserve(&mut scratch,1) { return None; }
    vec_push(&mut scratch,65);
    if bytes.len() > 0 {
        let mut done: Vec<u8> = vec_new();
        if !vec_try_reserve(&mut done,1) { return None; }
        vec_push(&mut done,2);
    }
    visit(&bytes,b"A",position(&mut hits,kind)?)?;
    Some(scratch[0] == 65)
}
fn pair(bytes: &[u8], label: &[u8], hits: &mut [u8], kind: u8) -> Option<bool> uses io {
    let ok = flag(&bytes,&label,position(&mut hits,kind)?)?;
    Some(ok)
}
fn single(bytes: &[u8], hits: &mut [u8], kind: u8) -> Option<bool> uses io {
    simple(&bytes,position(&mut hits,kind)?)?;
    Some(true)
}
fn guarded(bytes: &[u8], hits: &mut [u8], kind: u8, run: bool) -> Option<bool> uses io {
    if run && !flag(&bytes,b"A",position(&mut hits,kind)?)? { return None; }
    Some(true)
}
fn repeat(bytes: &[u8], hits: &mut [u8], last: u8) -> Option<usize> uses io,alloc {
    let mut i = 0usize;
    while i < 2
        decreases 2-i
    {
        let mut local: Vec<u8> = vec_new();
        if !vec_try_reserve(&mut local,1) { return None; }
        vec_push(&mut local,65);
        let mode = if i == 0 { 1u8 } else { last };
        visit(&bytes,&local,position(&mut hits,mode)?)?;
        i += 1;
    }
    Some(i)
}
fn shared(bytes: &[u8]) -> Option<bool> uses io {
    visit(&bytes,b"A",same(&bytes)?)?;
    let ok = flag(b"AB",b"B",same(&bytes)?)?;
    Some(!ok)
}
fn main() -> u8 uses io,alloc {
    let mut hits: [u8;1] = [0;1];
    if direct(b"AB",&mut hits,0) != None || hits[0] != 1 { return 1; }
    if direct(b"AB",&mut hits,2) != None || hits[0] != 2 { return 2; }
    if direct(b"AB",&mut hits,1) != Some(true) || hits[0] != 3 { return 3; }
    print_str("|");
    if pair(b"AB",b"A",&mut hits,1) != Some(true) || hits[0] != 4 { return 4; }
    if pair(b"AB",b"A",&mut hits,2) != Some(false) || hits[0] != 5 { return 5; }
    if pair(b"AB",b"A",&mut hits,0) != None || hits[0] != 6 { return 6; }
    print_str("|");
    if single(b"A",&mut hits,1) != Some(true) || hits[0] != 7 { return 7; }
    if single(b"A",&mut hits,0) != None || hits[0] != 8 { return 8; }
    print_str("|");
    if guarded(b"AB",&mut hits,0,false) != Some(true) || hits[0] != 8 { return 9; }
    if guarded(b"AB",&mut hits,1,true) != Some(true) || hits[0] != 9 { return 10; }
    if guarded(b"AB",&mut hits,2,true) != None || hits[0] != 10 { return 11; }
    if guarded(b"AB",&mut hits,0,true) != None || hits[0] != 11 { return 12; }
    print_str("|");
    if repeat(b"A",&mut hits,1) != Some(2) || hits[0] != 13 { return 13; }
    if repeat(b"A",&mut hits,0) != None || hits[0] != 15 { return 14; }
    if repeat(b"A",&mut hits,2) != None || hits[0] != 17 { return 15; }
    print_str("|");
    if shared(b"A") != Some(true) || shared(b"") != None { return 16; }
    0
}
MKT
reject() {
    sed "$1" "$tmp/source" > "$tmp/bad"
    if cmp -s "$tmp/source" "$tmp/bad"; then echo "Missing control for $1" >&2; exit 1; fi
    rc=0
    "$tool" < "$tmp/bad" > "$tmp/invalid.c" 2> "$tmp/error" || rc=$?
    test "$rc" = 1 && grep -q 'unsupported or invalid' "$tmp/error" || {
        echo "Expected refusal for $1" >&2; exit 1;
    }
}
printf '%s' 'iiviv|ififi|isi|ififi|iviviviiviv|rvrfr' > "$tmp/expected"
for tool do
    "$tool" < "$tmp/source" > "$tmp/program.c"
    set -- -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all; fi
    "${CC:-cc}" "$@" "$tmp/program.c" -o "$tmp/run"
    "$tmp/run" > "$tmp/out"
    cmp "$tmp/out" "$tmp/expected"
    # Check each failure path, including the period after the sibling
    # block has closed and the period before the loop back-edge.
    awk '
        /^m_opt_bool f_[0-9]+_direct\(.*\) \{$/ { owner="scratch"; next }
        /^m_opt_usize f_[0-9]+_repeat\(.*\) \{$/ { owner="local"; next }
        /^m_opt_bool f_[0-9]+_(pair|shared)\(.*\) \{$/ { owner="" }
        owner != "" && / = f_[0-9]+_(position|visit)\(/ {
            if (getline <= 0 || $0 !~ /^if\(!t[0-9_]+\.some\)\{$/) exit 1
            if (getline <= 0 || $0 != "free(v_" owner ".data);") exit 1
            if (getline <= 0 || $0 !~ /^return \(m_opt_(bool|usize) \)\{0\};\}$/) exit 1
            path[owner]++
        }
        END { if (path["local"] != 2 || path["scratch"] != 2) exit 1 }
    ' "$tmp/program.c" || { echo 'Missing cleanup at a propagation boundary' >&2; exit 1; }
    reject 's/visit(\&bytes,b"A",position/visit(\&hits,b"A",position/'
    reject 's/visit(\&bytes,b"A",position/visit(\&bytes,\&hits,position/'
    reject 's/flag(\&bytes,\&label,position/flag(\&bytes,\&hits,position/'
    reject 's/visit(\&bytes,b"A",position/visit(\&mut bytes,b"A",position/'
    reject 's/visit(\&bytes,b"A",position/visit(\&bytes,\&mut scratch,position/'
    reject 's/visit(\&bytes,b"A",position/visit(\&bytes,\&bytes[0..1],position/'
    reject 's/visit(\&bytes,b"A",position/visit(\&bytes,65,position/'
    reject 's/visit(\&bytes,b"A",position/visit(\&bytes,b"A",b"B",position/'
    reject '/visit(\&bytes,b"A",position/s/kind)?/kind)??/'
    reject '/visit(\&bytes,b"A",position/s/kind)?/kind)/'
    reject '/visit(\&bytes,b"A",position/s/?)?;/?)??;/'
    reject '/visit(\&bytes,b"A",position/s/position(\&mut hits,kind)/flag(\&bytes,b"A",0)/'
    reject 's/let ok = flag(\&bytes,\&label,/let ok = flag(\&bytes,\&label,0,/'
    reject 's/let ok = flag(\&bytes,\&label,position(\&mut hits,kind)?)?;/let ok = flag(\&bytes,\&label,position(\&mut hits,kind)?)? \&\& true;/'
    reject 's/let ok = flag(\&bytes,\&label,position(\&mut hits,kind)?)?;/let ok = !flag(\&bytes,\&label,position(\&mut hits,kind)?)?;/'
    reject 's/visit(\&bytes,b"A",position(\&mut hits,kind)?)?;/visit(\&bytes,b"A",position(\&mut hits,kind)? + 1)?;/'
    reject 's/fn direct(/fn consume(raw: Vec<u8>) -> Option<usize> { Some(raw.len()) } fn direct(/;s/visit(\&bytes,b"A",position(\&mut hits,kind)?)?;/visit(\&scratch,b"A",consume(scratch)?)?;/;s/Some(scratch\[0\] == 65)/Some(true)/'
    reject '/^fn direct/s/uses io,alloc/uses alloc/'
    reject 's/fn main()/fn invalid(x: \&[u8], n: Option<usize>) -> bool uses io { visit(\&x,b"A",n?)?; true } fn main()/'
done
echo 'Nested direct, initializer, guard and loop calls passed exact event order, 16 outcomes, four cleanup paths and 19 refusals.'

