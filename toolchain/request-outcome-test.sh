#!/bin/sh
# Exercise move-only Result and Option payloads plus reserved writes.
# All request checks run offline using the pinned implementations.
set -eu
regular=$1
checked=$2
catalog=$3
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-request-outcomes.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

fail() { echo "Request ownership failed ($1)" >&2; exit 1; }
link() {
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" -std=c11 -Werror=return-type "$@" "$tmp/program.c" -o "$tmp/program"
}
build() {
    "$compiler" < "$1" > "$tmp/program.c" || fail "$1"
    link
}
trap_case() {
    sed "$2" "$tmp/$1" > "$tmp/bad"
    if cmp -s "$tmp/$1" "$tmp/bad"; then fail "$2 absent"; fi
    build "$tmp/bad"
    rc=0
    "$tmp/program" > "$tmp/out" 2> "$tmp/error" || rc=$?
    [ "$rc" = 101 ] || fail "$2"
}
reject() {
    rc=0
    "$compiler" < "$tmp/bad" > "$tmp/program.c" 2> "$tmp/error" || rc=$?
    [ "$rc" = 1 ] || fail "$1"
}

modules="rq_error rq_bytes h1_bytes h1_fields h1_framing h1_writer url rq_request rq_tls rq_redirect"
{
    for name in $modules; do printf 'mod %s;\n' "$name"; done
    cat <<'MKT'
fn main() uses alloc {
    let accepted = rq_request::request(b"GET", b"http://example.test/a?q");
    match accepted {
        Ok(r) => {
            assert r.method.len() == 3 && r.method[0] == 71;
            assert r.url.len() == 23 && r.url[20] == 97;
            assert r.body.len() == 0 && r.fields.len() == 0;
        }
        Err(_) => { assert false; }
    }
    let first = rq_request::request(b"", b"http://example.test");
    match first {
        Ok(_) => { assert false; }
        Err(e) => { assert e.status == rq_error::E_METHOD; }
    }
    let second = rq_request::request(b"GET", b"missing");
    match second {
        Ok(_) => { assert false; }
        Err(e) => { assert e.status == rq_error::E_URL; }
    }
    let mut headers: Vec<u8> = vec_new();
    let code = rq_request::field(&mut headers, b"X", b"ok");
    assert code == 0 && headers.len() == 7;
    assert headers[0] == 120 && headers[3] == 111;
    let refused = rq_request::field(&mut headers, b"Host", b"other");
    assert refused != 0 && headers.len() == 7;
    let mut body: Vec<u8> = vec_new();
    let a = rq_request::set_body(&mut body, b"old");
    let b = rq_request::json(&mut headers, &mut body, b"{}");
    assert a == 0 && b == 0 && body.len() == 2;
    assert body[0] == 123 && body[1] == 125;
    assert rq_request::has_field(&headers, b"Content-Type");
    let mut encoded: Vec<u8> = vec_new();
    let c = rq_request::form_append(&mut encoded, b"hi", b"a b");
    assert c == 0 && encoded.len() == 6 && encoded[4] == 43;
    let preserved = rq_redirect::action(307, b"POST");
    let changed = rq_redirect::action(303, b"POST");
    assert preserved == rq_redirect::KEEP && changed == rq_redirect::TO_GET;
    // Configuration validation and copying alone. This is a marker
    // consumed by rq_tls. No certificate parsing or TLS connection occurs.
    let config = rq_tls::tls_config(b"-----BEGIN CERTIFICATE-----", b"", b"");
    match config {
        Ok(t) => { assert t.roots.len() == 27 && t.cert_chain.len() == 0; }
        Err(_) => { assert false; }
    }
    let empty = rq_tls::tls_config(b"", b"", b"");
    match empty {
        Ok(_) => { assert false; }
        Err(e) => { assert e.status == rq_tls::E_ROOTS; }
    }
}
MKT
    for kind in file spec; do
        suffix=.mkt
        if [ "$kind" = spec ]; then suffix=.spec.mkt; fi
        for name in $modules; do
            case "$name" in
                h1_*) package=http1 ;;
                rq_*) package=reqwest ;;
                url) package=url ;;
            esac
            root="$catalog/$package/src"
            printf '\n#%s %s\n' "$kind" "$name"
            cat "$root/$name$suffix"
            if [ "$kind" = spec ] && [ -f "$root/$name.proof.mkt" ]; then
                printf '\n#proof %s\n' "$name"
                cat "$root/$name.proof.mkt"
            fi
        done
    done
} > "$tmp/request"

cat > "$tmp/demo" <<'MKT'
#[derive(Copy)] struct Problem { status: i64 }
struct Buffer { data: Vec<u8> }

fn create(bytes: &[u8]) -> Result<Buffer, Problem> uses alloc
    ensures bytes.len() == 0 ==> match result {Ok(_) => false, Err(e) => e.status == -9,}
    ensures bytes.len() > 0 ==> match result {Ok(b) => b.data[0] == bytes[0], Err(_) => false,}
    ensures match result { Ok(b) => b.data.len() == bytes.len(), Err(e) => e.status < 0, }
{
    if bytes.len() == 0 { return Err(Problem { status: -9 }); }
    let mut data: Vec<u8> = vec_new();
    let ok = vec_try_reserve(&mut data, bytes.len());
    assert ok;
    vec_extend_from_slice(&mut data, &bytes);
    Ok(Buffer { data: data })
}
fn forward(bytes: &[u8]) -> Result<Buffer, Problem> uses alloc {
    let owner: Result<Buffer, Problem> = create(&bytes);
    match owner {
        Ok(value) => { return Ok(value); }
        Err(error) => { return Err(error); }
    }
}
fn checked(bytes: &[u8]) -> Result<Buffer, Problem> uses alloc {
    let b: Buffer = create(&bytes)?;
    Ok(b)
}
fn replace(out: &mut Vec<u8>) -> u8 uses alloc
    requires out.len() > 0
    ensures out.len() == 0 && old(out).len() > 0
{
    let data: Vec<u8> = vec_new();
    let was: Vec<u8> = mem_replace(&mut out, data);
    was[0]
}
fn append(v: &mut Vec<u8>, x: u8) -> bool {
    if vec_capacity(&v) <= v.len() { return false; }
    vec_push(&mut v, x);
    true
}
fn extend(v: &mut Vec<u8>, s: &[u8]) -> bool {
    if s.len() > vec_capacity(&v) - v.len() { return false; }
    vec_extend_from_slice(&mut v, &s);
    true
}
fn bytes(ok: bool) -> Option<Vec<u8>> uses alloc {
    if !ok { return None; }
    let mut a:Vec<u8> = vec_new();
    let space = vec_try_reserve(&mut a, 2);
    assert space;
    vec_push(&mut a, 34);
    Some(a)
}
fn first(yes: bool) -> u8 uses alloc {
    let source = bytes(yes);
    let data: Vec<u8> = match source {Some(b) => b, None => {return 0;}};
    data[0]
}
fn owned() -> Result<Buffer, Problem> uses alloc {
    let source = create(b"two");
    source
}
fn main() uses alloc {
    let from_local = owned();
    match from_local { Ok(v) => { assert v.data[1] == 119; }, Err(_) => { assert false; } }
    let one = first(true);
    let none = first(false);
    assert one == 34 && none == 0;
    let mut out: Vec<u8> = vec_new();
    let nope = append(&mut out, 8);
    let too_many = extend(&mut out, b"x");
    assert !nope && !too_many && out.len() == 0;
    let ok = vec_try_reserve(&mut out, 3);
    assert ok;
    let wrote = append(&mut out, 9);
    let more = extend(&mut out, b"xy");
    assert wrote && more && out.len() == 3;
    let previous = replace(&mut out);
    assert previous == 9 && out.len() == 0;
    let r = forward(b"one");
    match r {
        Ok(b) => { assert b.data.len() == 3 && b.data[1] == 110; }
        Err(_) => { assert false; }
    }
    let value = checked(b"Q");
    match value {
        Ok(b) => { assert b.data.len() == 1 && b.data[0] == 81; }
        Err(_) => { assert false; }
    }
    let bad = checked(b"");
    match bad {
        Ok(_) => { assert false; }
        Err(e) => { assert e.status == -9; }
    }
}
MKT

cat > "$tmp/definitions" <<'MKT'
struct B { v:Vec<u8> }
#[derive(Copy)] struct E { n: u8 }
#[derive(Copy)] struct D { n: u8 }
fn build() -> Result<B,E> uses alloc {
    let data:Vec<u8> = vec_new();
    Ok(B { v:data })
}
fn make() -> Option<Vec<u8>> uses alloc {
    let data:Vec<u8> = vec_new();
    Some(data)
}
fn main() {}
MKT
# A direct call can now supply a fresh vector to the initializer.
# Exercise the original program and an early exit before any use.
sed '/^fn main() {}/d' "$tmp/definitions" > "$tmp/fresh"
cat >> "$tmp/fresh" <<'MKT'
fn consume() uses alloc { let v:Vec<u8> = match make() {Some(x)=>x,None=>{return;}}; }
fn absent() -> Option<Vec<u8>> uses alloc { None }
fn skip() uses alloc {
    let v:Vec<u8> = match absent() {Some(x)=>x,None=>{return;}};
    assert false;
}
fn clear(a: &mut Vec<u8>) -> usize {
    let old_data: Vec<u8> = mem_replace(&mut a, vec_new());
    old_data.len()
}
fn main() uses alloc {
    consume();
    skip();
    let mut v: Vec<u8> = vec_new();
    let ok = vec_try_reserve(&mut v, 3);
    assert ok;
    vec_extend_from_slice(&mut v, b"abc");
    let n = clear(&mut v);
    assert n == 3 && v.len() == 0;
}
MKT
cat > "$tmp/refusals" <<'MKT'
fn bad(r:Result<B,E>){}
fn bad()->Result<B,E>{ Err(E{n:0}) }
fn bad()->Result<B,E> uses alloc { Err(D{n:0}) }
fn bad()->Result<E,B> uses alloc { Ok(E{n:0}) }
fn bad()->Result<B,B> uses alloc { build() }
fn bad(source:&B)->Result<B,E> uses alloc { Ok(source) }
fn bad(source:B)->Result<B,E> uses alloc { Ok(source) }
fn bad() uses alloc { let r=build(); let copy=r; }
fn bad() uses alloc { let r=build(); let copy:Result<B,E> = r; }
fn bad() uses alloc { let mut r=build(); r=build(); }
fn bad(ok:bool) uses alloc { let mut r=build(); r=if ok {build()} else {build()}; }
fn bad(ok:bool) uses alloc { let mut r=build(); r=match ok {true=>build(),false=>build()}; }
fn bad() uses alloc { match build() { Ok(_) => {}, Err(_) => {} } }
fn bad() uses alloc { let r=build(); match r { Ok(b) => { let copy:B=b; }, Err(_) => {} } }
fn bad() uses alloc { let r=build(); match r { Ok(b) => { vec_push(&mut b.v,0); }, Err(_) => {} } }
fn bad() uses alloc { let r=build(); match r { Ok(b) => { let q: Vec<u8> = b.v; }, Err(_) => {} } }
fn bad()->B uses alloc { let r=build(); match r { Ok(b) => { return b; }, Err(_) => { return B{ v:vec_new() }; } } }
fn bad()->Result<B,D> uses alloc { let r:B=build()?; Ok(r) }
fn bad()->Result<B,E> uses alloc { let r=build(); let q:B=r?; Ok(q) }
fn bad()->Result<B,E> uses alloc ensures false ==> match result {Ok(_) => true, Ok(_) => true,} { build() }
fn bad()->Result<B,E> uses alloc ensures false ==> match result {Ok(_) => true, Err(e) => e.invalid == 0,} { build() }
fn bad()->Result<B,E> uses alloc ensures 0 ==> match result {Ok(_) => true, Err(_) => true,} { build() }
fn bad()->Result<B,E> uses alloc ensures true ==> match result {Ok(_) => 1, Err(_) => true,} { build() }
fn bad()->Result<B,E> uses alloc ensures true ==> match result {Ok(_) => true,} { build() }
fn bad(a:&mut Vec<u8>,b:u8) { vec_push(&mut a,b); }
fn bad(a:&mut Vec<u8>,s:&[u8]) { vec_extend_from_slice(&mut a,&s); }
fn bad(a:&mut Vec<u8>,b:&mut Vec<u8>) { if b.len()>=vec_capacity(&a){return;} vec_push(&mut a,1); }
fn bad(a:&mut Vec<u8>,b:&mut Vec<u8>) { if a.len()>=vec_capacity(&b){return;} vec_push(&mut a,1); }
fn bad(a:&mut Vec<u8>) { if a.len()>vec_capacity(&a){return;} vec_push(&mut a,1); }
fn bad(a:&mut Vec<u8>) { if a.len()>=vec_capacity(&a){return;} vec_push(&mut a,1); vec_push(&mut a,2); }
fn bad(a:&mut Vec<u8>) { if a.len()>=vec_capacity(&a){} vec_push(&mut a,1); }
fn bad(a:&mut Vec<u8>) { if a.len()>=vec_capacity(&a){return;} let ok = vec_try_reserve(&mut a,1); }
fn bad(a:&mut Vec<u8>,b:&[u8],s:&[u8]) { if b.len()>vec_capacity(&a)-a.len(){return;} vec_extend_from_slice(&mut a,&s); }
fn bad(a:&mut Vec<u8>,b:&[u8],ok:bool) { if ok && b.len()>vec_capacity(&a)-a.len(){return;} vec_extend_from_slice(&mut a,&b); }
fn bad(a:&mut Vec<u8>,b:&[u8]) { if b.len()>vec_capacity(&a){return;} vec_extend_from_slice(&mut a,&b); }
fn bad(a:&mut Vec<u8>) uses alloc { let b:Vec<u8> = vec_new(); let x:Vec<u8> = mem_replace(&mut a,b); let n=b.len(); }
fn bad(a:&mut Vec<u8>) uses alloc { let b:Vec<u64> = vec_new(); let x:Vec<u8> = mem_replace(&mut a,b); }
fn bad(a:&mut Vec<u8>) uses alloc { let x:Vec<u8> = mem_replace(&mut a,a); }
fn bad(a:&mut Vec<u8>) uses alloc { let x:Vec<u8> = mem_replace(&mut a,vec_new(1)); }
fn bad(a:&mut Vec<u8>) uses alloc { let b:Vec<u8> = vec_new(); let x:Vec<u8> = mem_replace(&a,b); }
fn bad(a:&mut Vec<u8>) uses alloc { let b:Vec<u8> = vec_new(); let x:Vec<u8> = mem_replace(&mut a[0],b); }
fn bad(a:&mut Vec<u8>) uses alloc { let b:Vec<u8> = vec_new(); while false decreases 0 {let x:Vec<u8> = mem_replace(&mut a,b);} }
fn bad() uses alloc { let o=make(); let v:Vec<u8> = match o {Some(b)=>b,None=>{return;}}; match o {Some(_)=>{},None=>{}} }
fn bad() uses alloc { let o=make(); let v:Vec<u8> = match o {Some(b)=>b,None=>vec_new()}; }
fn bad() uses alloc { let o=make(); let b:Vec<u8> = vec_new(); let v:Vec<u8> = match o {Some(x)=>b,None=>{return;}}; }
fn bad() uses alloc { let v:Vec<u8> = match make() {Some(x)=>x,None=>{return;}}; let use_after = x.len(); }
fn bad() uses alloc { let o=make(); while false decreases 0 { let v:Vec<u8> = match o {Some(b)=>b,None=>{return;}}; } }
fn bad() uses alloc { let o=make(); let v:Vec<u8> = match o {Some(b)=>b,None=>{}}; }
MKT

for compiler in "$regular" "$checked"; do
    build "$tmp/request"
    "$tmp/program"
    if [ "$compiler" = "$checked" ]; then
        [ "$(grep -c '^m_bool admitted=1;' "$tmp/program.c")" = 176 ] || fail 'missing proposals'
    fi
    link -DMAKOTO_TEST
    "$tmp/program"
    build "$tmp/demo"
    "$tmp/program"
    build "$tmp/definitions"
    "$tmp/program"
    build "$tmp/fresh"
    "$tmp/program"
    while IFS= read -r line; do
        { cat "$tmp/definitions"; printf '%s\n' "$line"; } > "$tmp/bad"
        reject "$line"
    done < "$tmp/refusals"
done
compiler=$checked
trap_case demo 's/e.status == -9,/e.status == -8,/'
trap_case demo 's/b.data\[0\] == bytes\[0\]/b.data[0] != bytes[0]/'
trap_case demo 's/old(out).len() > 0/old(out).len() == 0/'
trap_case demo 's/was\[0\]/was[3]/'
echo 'Owned results and reserved writes passed 176 library proposals, four traps and 48 refusals.'
