#!/bin/sh
# A successful match moves the buffer into one typed local. On failure,
# all earlier buffers have to be released along with the empty option.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-optional-slots.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Optional slot vector failure (%s)\n' "$1" >&2; exit 1; }
build() {
    "$tool" < "$1" > "$tmp/program.c" || fail "$1"
    if [ "${SANITIZE:-0}" = 1 ]; then
        cc -std=c11 -Werror=return-type -fsanitize=address,undefined -fno-sanitize-recover=all "$tmp/program.c" -o "$tmp/run"
    else
        cc -std=c11 -Werror=return-type "$tmp/program.c" -o "$tmp/run"
    fi
}
reject() {
    rc=0
    "$tool" < "$1" > "$tmp/invalid.c" 2> "$tmp/err" || rc=$?
    [ "$rc" = 1 ] || fail "$2"
}
for type in i64 u64 usize; do
    cat <<MKT
fn zeros_$type(n: usize) -> Option<Vec<$type>> uses alloc {
    let mut v: Vec<$type> = vec_new();
    if !vec_try_reserve(&mut v, n) { return None; }
    let mut i: usize = 0;
    while i < n invariant i <= n decreases n - i {
        vec_push(&mut v, 0);
        i += 1;
    }
    Some(v)
}
MKT
done > "$tmp/constructors"
cp "$tmp/constructors" "$tmp/source"
cat >> "$tmp/source" <<'MKT'
fn empty() -> Option<Vec<i64>> uses alloc { Some(vec_new()) }
fn fresh() -> bool uses alloc {
    let maybe: Option<Vec<i64>> = empty();
    let mut slots: Vec<i64> = match maybe {
        Some(v) => v,
        None => { return false; }
    };
    assert slots.len() == 0;
    if !vec_try_reserve(&mut slots, 1) { return false; }
    vec_push(&mut slots, -7i64);
    slots[0] == -7i64
}
fn check_slots(n: usize) -> bool uses alloc {
    let hm: Option<Vec<i64>> = zeros_i64(n);
    let mut handles: Vec<i64> = match hm {
        Some(v) => v,
        None => { return false; }
    };
    let sm: Option<Vec<u64>> = zeros_u64(n);
    let since: Vec<u64> = match sm {
        Some(v) => v,
        None => { return false; }
    };
    let lm: Option<Vec<usize>> = zeros_usize(n);
    let key_lens: Vec<usize> = match lm {
        Some(v) => v,
        None => { return false; }
    };
    assert handles.len() == n;
    assert since.len() == n && key_lens.len() == n;
    if n > 0 {
        assert handles[0] == 0i64;
        assert since[0] == 0u64 && key_lens[0] == 0usize;
        handles[0] = -51i64;
        assert handles[0] == -51i64;
    }
    true
}
fn main() uses alloc {
    assert fresh();
    assert check_slots(4);
    assert check_slots(0);
    assert !check_slots(usize::MAX);
}
MKT
cat > "$tmp/refused" <<'MKT'
fn main() uses alloc { let a: Option<Vec<i64>> = zeros_u64(2); }
fn main() uses alloc { let a: Option<Vec<usize>> = zeros_i64(2); }
fn main() uses alloc { let a: Option<Vec<u64>> = zeros_usize(2); }
fn main() uses alloc { let a: Option<Vec<i64>> = zeros_i64(2); let b = a; }
fn main() uses alloc { let a: Option<Vec<i64>> = zeros_i64(2); let b: Option<Vec<i64>> = a; }
fn main() uses alloc { let mut a: Option<Vec<i64>> = zeros_i64(2); }
fn main() uses alloc { let a: Option<Vec<i64>> = zeros_i64(2); a = None; }
fn main() uses alloc { let a: Option<Vec<i64>> = zeros_i64(2); let b: Option<Vec<i64>> = Some(a); }
fn main() uses alloc { let a: Option<Vec<i64>> = zeros_i64(2); let a: usize = 3; }
fn main() uses alloc { let a: Option<Vec<i64>> = zeros_i64(2); let b: Vec<i64> = a; }
fn main() uses alloc { let a: Option<Vec<i64>> = zeros_i64(2); assert a == None; }
fn main() uses alloc { let a: Option<Vec<i64>> = zeros_i64(2); let b: Vec<u64> = match a {Some(x)=>x, None=>{return;} }; }
fn main() uses alloc { let a: Option<Vec<i64>> = zeros_i64(2); let b: Vec<i64> = match a {Some(x)=>x, None=>{return;} }; let c:Vec<i64> = match a {Some(x)=>x,None=>{return;}}; }
fn main() uses alloc { let a: Option<Vec<i64>> = zeros_i64(2); let b: Vec<i64> = match a {Some(x)=>x, None=>vec_new() }; }
fn main() uses alloc { let a: Option<Vec<i64>> = zeros_i64(2); let b: Vec<i64> = match a {Some(x)=>x, None=>{vec_new()} }; }
fn main() uses alloc { let a: Option<Vec<i64>> = zeros_i64(2); let b: Vec<i64> = match a {Some(x)=>z, None=>{return;} }; }
fn main() uses alloc { let a: Option<Vec<i64>> = zeros_i64(2); let b: Vec<i64> = match a {Some(_)=>_, None=>{return;} }; }
fn main() uses alloc { let a: Option<Vec<i64>> = zeros_i64(2); let b: Vec<i64> = match a {Some(x)=>x, Some(y)=>y, }; }
fn main() uses alloc { let a: Option<Vec<i64>> = zeros_i64(2); let b: Vec<i64> = match a {Some(x)=>x, }; }
fn main() uses alloc { let a: Option<Vec<i64>> = zeros_i64(2); let a: Vec<i64> = match a {Some(x)=>x,None=>{return;}}; }
fn main() uses alloc { let a: Option<Vec<i64>> = zeros_i64(2); match a {Some(x)=>{},None=>{}} }
fn main() uses alloc { let a: Option<Vec<i64>> = zeros_i64(2); let x:usize = match a {Some(x)=>0,None=>1,}; }
fn main() uses alloc { let a: Option<Vec<i64>> = zeros_i64(2); let mut i:usize=0;while i<2 decreases 2-i {let b:Vec<i64> = match a {Some(x)=>x,None=>{return;}};i+=1;} }
fn main() uses alloc { let a: Option<Vec<i64>> = zeros_i64(2); let b:Vec<i64> = match zeros_i64(2) {Some(x)=>x,None=>{return;}}; }
fn main() uses alloc { let a: Vec<i64> = vec_new(); let b: Option<Vec<i64>> = Some(a); }
fn main() uses alloc { let _ = zeros_i64(3); }
fn main() uses alloc { zeros_i64(3); }
fn bad(x: Option<Vec<i64>>) uses alloc {} fn main(){}
fn bad(x: &mut Vec<i64>) -> Option<Vec<i64>> uses alloc { Some(x) } fn main(){}
fn bad() -> Option<Vec<usize>> uses alloc {let a:Vec<i64> = vec_new();Some(a)} fn main(){}
fn bad() -> Option<Vec<i64>> uses alloc {let a:Vec<usize> = vec_new();Some(a)} fn main(){}
fn bad() -> Option<Vec<i64>> {None} fn main(){}
struct Thing { values: Option<Vec<i64>> } fn main(){}
fn bad() -> Option<Vec<i64>> uses alloc {let a: Option<Vec<i64>> = zeros_i64(2); a} fn main(){}
fn bad() -> Option<Vec<i64>> uses alloc {Some(vec_new(1))} fn main(){}
fn bad() -> Option<Vec<i64>> uses alloc {Some(4i64)} fn main(){}
fn bad() -> Option<Vec<i64>> uses alloc {let v:Vec<i64> = vec_new();Some(v,v)} fn main(){}
MKT
for tool in "$1" "$2"; do
    build "$tmp/source"
    "$tmp/run"
    for type in u64 usize; do
        sed -e "s/= zeros_$type(n);/= zeros_$type(usize::MAX);/" \
            -e 's/assert check_slots(/assert !check_slots(/g' "$tmp/source" > "$tmp/early"
        build "$tmp/early"
        "$tmp/run"
    done
    count=0
    while IFS= read -r program; do
        { cat "$tmp/constructors"; printf '%s\n' "$program"; } > "$tmp/case"
        reject "$tmp/case" "$program"
        count=$((count+1))
    done < "$tmp/refused"
done
printf 'Optional signed, unsigned and index vectors passed all three failure paths and %s refusals.\n' "$count"
