#!/bin/sh
# Signed vector storage shares a word width with usize and u64. Crossing
# that boundary requires a value conversion, including in record fields.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-signed-vector.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Signed vector failure (%s)\n' "$1" >&2; exit 1; }
build() {
    "$tool" < "$1" > "$tmp/program.c" || fail "$1"
    if [ "${SANITIZE:-0}" = 1 ]; then
        cc -std=c11 -Werror=return-type -fsanitize=address,undefined -fno-sanitize-recover=all "$tmp/program.c" -o "$tmp/run"
    else
        cc -std=c11 -Werror=return-type "$tmp/program.c" -o "$tmp/run"
    fi
}
trap_case() {
    sed "$1" "$tmp/source" > "$tmp/trap"
    if cmp -s "$tmp/source" "$tmp/trap"; then fail "missing $1"; fi
    build "$tmp/trap"
    rc=0
    "$tmp/run" 2> "$tmp/err" || rc=$?
    [ "$rc" = 101 ] || fail "$1"
}
cat > "$tmp/source" <<'MKT'
struct Store { entries: Vec<i64> }
fn fresh() -> Store uses alloc {
    let mut entries: Vec<i64> = vec_new();
    assert vec_try_reserve(&mut entries, 2);
    vec_push(&mut entries, i64::MIN);
    vec_push(&mut entries, -1i64);
    Store { entries: entries }
}
fn write(x: &mut Vec<i64>, n: i64) uses alloc {
    assert vec_try_reserve(&mut x, 1);
    vec_push(&mut x, n);
    assert x[0] == -1i64;
    x[0] = i64::MIN;
}
fn main() uses alloc {
    let mut v: Vec<i64> = vec_new();
    assert vec_try_reserve(&mut v, 2);
    vec_push(&mut v, -1i64);
    write(&mut v, 17i64);
    assert v[0] == i64::MIN;
    assert v[1] == 17i64;
    assert vec_capacity(&v) >= v.len();
    let r: i64 = vec_remove(&mut v, 0);
    assert r == i64::MIN && v.len() == 1;
    let mut s = fresh();
    assert s.entries[0] == i64::MIN;
    assert s.entries[1] == -1i64;
    s.entries[0] = -17i64;
    assert s.entries[0] == -17i64;
}
MKT
cat > "$tmp/refused" <<'MKT'
fn main(){ let mut v:Vec<i64> = vec_new(); }
fn main() uses alloc { let mut v:Vec<i64> = vec_new(); let x=v; }
fn main() uses alloc { let mut v:Vec<i64> = vec_new(); let x:Vec<i64> = v; }
fn main() uses alloc { let mut v:Vec<i64> = vec_new(); v=vec_new(); }
fn main() uses alloc { let mut v:Vec<i64> = vec_new(); let a:&mut Vec<i64> = &mut v; }
fn main() uses alloc { let mut v:Vec<i64> = vec_new(); let a:&Vec<i64> = &v; }
fn main() uses alloc { let mut v:Vec<i64> = vec_new(); let a:&mut [u64] = &mut v; }
fn main() uses alloc { let mut v:Vec<i64> = vec_new(); let a:&[u64] = &v; }
fn main() uses alloc { let v:Vec<i64> = vec_new(); vec_push(&mut v,1); }
fn main() uses alloc { let mut v:Vec<i64> = vec_new(); vec_push(&mut v,1usize); }
fn main() uses alloc { let mut v:Vec<i64> = vec_new(); vec_extend_from_slice(&mut v,b"bad"); }
fn main() uses alloc { let mut v:Vec<i64> = vec_new(); vec_extend_from_slice(&mut v,&v); }
fn main() uses alloc { let mut v:Vec<i64> = vec_new(); vec_extend_from_slice(&mut v,&v[0..0]); }
fn main() uses alloc { let mut v:Vec<i64> = vec_new(); vec_push(&mut v,v[0]); }
fn main() uses alloc { let mut v:Vec<i64> = vec_new(); v[0]=1usize; }
fn main() uses alloc { let mut v:Vec<i64> = vec_new(); let x:usize=v[0]; }
fn main() uses alloc { let mut v:Vec<i64> = vec_new(); let x:Vec<usize> = v; }
fn main() uses alloc { let mut v:Vec<i64> = vec_new(); let x:usize=vec_remove(&mut v, 0); }
fn main() uses alloc { let mut v:Vec<i64> = vec_new(); let x:u64=vec_remove(&mut v, 0u64); }
fn main() uses alloc { let mut v:Vec<i64> = vec_new(); let words=[1usize,2]; vec_extend_from_slice(&mut v,&words); }
fn bad(v:Vec<i64>){} fn main(){}
fn bad(v:&mut Vec<i64>) -> &mut Vec<i64> { &mut v } fn main(){}
fn bad(v:&Vec<i64>) -> &Vec<i64> { &v } fn main(){}
fn bad(v:&mut Vec<i64>) -> Vec<i64> uses alloc { v } fn main(){}
fn bad(v:&mut Vec<i64>){ vec_push(&mut v,1); } fn main(){}
fn bad(v:&mut Vec<i64>) uses alloc { let ok=vec_try_reserve(&mut v,4u64); } fn main(){}
fn bad(v:&mut Vec<i64>) -> Vec<usize> uses alloc { v } fn main(){}
fn bad(v:&mut Vec<i64>) uses alloc { vec_push(&mut v[0..1],1); } fn main(){}
fn bad(v:&Vec<i64>) uses alloc { vec_push(&mut v,1); } fn main(){}
fn bad(v:&Vec<i64>) { v[0] += 3; } fn main(){}
fn bad(v:&Vec<i64>) { let x=vec_remove(&mut v,0); } fn main(){}
fn bad(v:&Vec<i64>) { slice_swap(&mut v,0,1); } fn main(){}
fn f(v:&[usize]){} fn bad(v:&mut Vec<i64>){ f(&v); } fn main(){}
fn f(v:&mut [usize]){} fn bad(v:&mut Vec<i64>){ f(&mut v); } fn main(){}
fn f(v:&mut Vec<i64>){} fn bad(v:&mut [u64]){ f(&mut v); } fn main(){}
fn f(v:&mut Vec<i64>){} fn bad(v:&mut Vec<usize>){ f(&mut v); } fn main(){}
fn f(v:&mut Vec<usize>){} fn bad(v:&mut Vec<i64>){ f(&mut v); } fn main(){}
fn f(v:&Vec<i64>){} fn bad(v:&mut Vec<i64>){ f(&mut v); } fn main(){}
fn f(v:&Vec<i64>){} fn bad(v:&mut Vec<usize>){ f(&v); } fn main(){}
fn f(v:&mut Vec<i64>){} fn bad(v:&Vec<i64>){ f(&mut v); } fn main(){}
fn f(v:&mut [u64], w:&[u64]){} fn bad(v:&mut Vec<i64>){ f(&mut v[0..1],&v); } fn main(){}
fn f(v:&mut Vec<i64>, w:&Vec<i64>){} fn bad(v:&mut Vec<i64>){ f(&mut v,&v); } fn main(){}
fn f(v:&mut Vec<i64>){let x:&mut Vec<i64> = match true { true=>&mut v,false=>&mut v, };} fn main(){}
fn f(v:&Vec<i64>){let x:&Vec<i64> = match true { true=>&v,false=>&v, };} fn main(){}
fn main() uses alloc {let mut v: Vec<i64> = vec_new(); vec_push(&mut v, 1u64);}
fn main() uses alloc {let mut v: Vec<i64> = vec_new(); v[0] = 1u64;}
fn main() uses alloc {let mut v: Vec<i64> = vec_new(); let x:u64 = v[0];}
fn main() uses alloc {let mut v: Vec<i64> = vec_new(); let x:u64 = vec_remove(&mut v,0);}
fn main() uses alloc {let mut v: Vec<i64> = vec_new(); let x:Vec<u64> = v;}
fn main() uses alloc {let mut v: Vec<u64> = vec_new(); vec_push(&mut v, -1i64);}
fn f(x:&mut Vec<i64>){} fn main() uses alloc {let mut v: Vec<u64> = vec_new(); f(&mut v);}
fn f(x:&mut Vec<u64>){} fn main() uses alloc {let mut v: Vec<i64> = vec_new(); f(&mut v);}
fn f(x:&Vec<u64>){} fn main() uses alloc {let mut v: Vec<i64> = vec_new(); f(&v);}
fn f(x:&[u64]){} fn main() uses alloc {let mut v: Vec<i64> = vec_new(); f(&v);}
fn f(x:&mut [u64]){} fn main() uses alloc {let mut v: Vec<i64> = vec_new(); f(&mut v);}
fn f(x:&mut Vec<i64>, y:&mut Vec<i64>){} fn main() uses alloc {let mut v: Vec<i64> = vec_new(); f(&mut v,&mut v);}
struct Row { a:Vec<i64> } fn main() uses alloc {let v: Vec<u64> = vec_new(); let s=Row{a:v};}
struct Row { a:Vec<i64> } fn main() uses alloc {let v: Vec<i64> = vec_new(); let s=Row{a:v}; assert v.len()==0;}
struct Row { a:Vec<i64> } fn f(s:&mut Row){s.a[0]=2u64;} fn main(){}
struct Row { a:Vec<i64> } fn f(s:&Row){s.a[0]=-1i64;} fn main(){}
MKT
for tool in "$1" "$2"; do
    build "$tmp/source"
    "$tmp/run"
    trap_case 's/v\[1\] == 17/v[2] == 17/'
    trap_case 's/x\[0\] = i64/x[2] = i64/'
    trap_case 's/vec_remove(&mut v, 0)/vec_remove(\&mut v, 2)/'
    trap_case 's/s.entries\[0\] = -17/s.entries[2] = -17/'
    trap_case 's/s.entries\[1\] == -1/s.entries[2] == -1/'
    count=0
    while IFS= read -r program; do
        rc=0
        printf '%s\n' "$program" | "$tool" > "$tmp/invalid.c" 2> "$tmp/err" || rc=$?
        [ "$rc" = 1 ] || fail "$program"
        count=$((count+1))
    done < "$tmp/refused"
done
printf 'Signed vectors, record fields and exclusive loans passed %s refusals and five traps.\n' "$count"
