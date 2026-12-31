#!/bin/sh
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-optional-choice.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Optional sum transfer failed ($1)" >&2; exit 1; }
cat > "$tmp/main" <<'MKT'
#[linear]
struct Left { id: u64 }
#[linear]
struct Right { count: usize }
#[linear]
struct Holder { field: Option<Result<Left, Right>> }
#[derive(Copy)]
struct Error { status: i64 }
fn left(n: u64) -> Result<Left, Error> {
    if n == 0 { return Err(Error { status: -3 }); }
    Ok(Left { id: n })
}
fn right(n: usize) -> Result<Right, Error> {
    if n == 0 { return Err(Error { status: -4 }); }
    Ok(Right { count: n })
}
fn wrap_left(n: u64) -> Result<Holder, i64> {
    let source: Result<Left, Error> = left(n);
    match source {
        Ok(x) => Ok(Holder { field: Some(Ok(x)) }),
        Err(e) => Err(e.status),
    }
}
fn wrap_right(n: usize) -> Result<Holder, i64> {
    let source: Result<Right, Error> = right(n);
    match source {
        Ok(x) => Ok(Holder { field: Some(Err(x)) }),
        Err(e) => Err(e.status),
    }
}
fn empty() -> Result<Holder, i64> {
    Ok(Holder { field: None })
}
fn see_left(x: &Left) -> u64 { x.id }
fn see_right(x: &Right) -> u64 { x.count as u64 }
fn release_left(x: Left) -> u64 { let Left { id } = x; id }
fn release_right(x: Right) -> u64 { let Right { count } = x; count as u64 }
fn observe(s: &Option<Result<Left, Right>>) -> u64 {
    let v: u64 = match s {
        Some(Ok(a)) => see_left(&a),
        Some(Err(b)) => see_right(&b),
        None => 0,
    };
    v
}
fn count(s: &Holder) -> u64 {
    match s.field {
        Some(_) => observe(&s.field),
        None => 0,
    }
}
fn close(s: Holder) -> u64 {
    let Holder { field } = s;
    match field {
        Some(Ok(a)) => release_left(a),
        Some(Err(b)) => release_right(b),
        None => 0,
    }
}
fn promote(input: Option<Left>) -> Option<Holder> {
    match input {
        Some(t) => Some(Holder { field: Some(Ok(t)) }),
        None => None,
    }
}
fn promote_right(input: Option<Right>) -> Option<Holder> {
    match input {
        Some(t) => Some(Holder { field: Some(Err(t)) }),
        None => None,
    }
}
fn change(input: Left, code: &[u8], time: u64) -> Result<Right, Error> {
    let Left { id } = input;
    if code.len() == 0 || time == 0 { return Err(Error { status: -9 }); }
    Ok(Right { count: (id + time) as usize })
}
fn promote_via(input: Option<Left>, code: &[u8], time: u64) -> Option<Holder> {
    match input {
        Some(t) => {
            let tick: u64 = time + 1;
            let transformed: Result<Right, Error> = change(t, &code, tick);
            match transformed {
                Ok(y) => Some(Holder { field: Some(Err(y)) }),
                Err(_) => None,
            }
        }
        None => None,
    }
}
fn drain_via(slot: &mut Option<Left>, code: &[u8]) uses io {
    let before: Option<Left> = mem_replace(&mut slot, None);
    let moved: Option<Holder> = promote_via(before, &code, 2);
    watch(moved);
}
fn watch(holder: Option<Holder>) uses io {
    match holder {
        Some(h) => {
            let p: u64 = count(&h);
            let n: u64 = close(h);
            print_uint(p + n);
        }
        None => print_uint(0),
    }
}
fn expire(input: Option<Left>) {
    match input {
        Some(x) => { let n: u64 = release_left(x); }
        None => {}
    }
}
fn drain(slot: &mut Option<Left>) uses io {
    let before: Option<Left> = mem_replace(&mut slot, None);
    let moved: Option<Holder> = promote(before);
    watch(moved);
}
fn install(slot: &mut Option<Left>, t: Left) {
    let old_slot: Option<Left> = mem_replace(&mut slot, Some(t));
    expire(old_slot);
}
fn publish(slot: &mut Option<Left>) {
    let made: Result<Left, Error> = left(12);
    match made {
        Err(e) => {}
        Ok(x) => { install(&mut slot, x); }
    }
}
fn main() uses io {
    let mut state: Option<Left> = None;
    drain(&mut state);
    publish(&mut state);
    drain(&mut state);
    drain(&mut state);
    publish(&mut state);
    drain_via(&mut state, b"ok");
    publish(&mut state);
    drain_via(&mut state, b"");
    expire(state);
}
MKT
link() {
    set -- -std=c11 -pthread -Werror=return-type
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/client.c" -o "$tmp/client"
}
for tool in "$regular" "$checked"; do
    "$tool" < "$tmp/main" > "$tmp/client.c" || fail compile
    link
    [ "$("$tmp/client")" = 0240300 ] || fail execution
done
n=0
reject() {
    sed "$2" "$tmp/main" > "$tmp/bad"
    if cmp -s "$tmp/main" "$tmp/bad"; then fail "unchanged $1"; fi
    for tool in "$regular" "$checked"; do
        if "$tool" < "$tmp/bad" > "$tmp/client.c" 2> "$tmp/diag"; then fail "$1"; fi
        grep -q 'unsupported or invalid' "$tmp/diag" || fail "diagnostic $1"
    done
    n=$((n+1))
}
reject forgotten 's/Some(t) => Some(Holder { field: Some(Ok(t)) })/Some(t) => None/'
reject lost-empty 's/Some(Holder { field: Some(Ok(t)) })/Some(Holder { field: None })/'
reject crossed 's/field: Some(Ok(t))/field: Some(Err(t))/'
reject crossed-right 's/field: Some(Err(t))/field: Some(Ok(t))/'
reject unknown-donor 's/field: Some(Err(t))/field: Some(Err(q))/'
reject wildcard 's/Some(t) => Some(Holder/Some(_) => Some(Holder/'
reject alias 's/watch(moved);/watch(moved); watch(moved);/'
reject reuse 's/watch(moved);/watch(moved); expire(before);/'
reject bypass 's/watch(moved);/if false { watch(moved); }/'
reject extra-exit 's/watch(moved);/if false { return; } watch(moved);/'
reject forgotten-return '/watch(moved);/d'
reject untyped 's/let moved: Option<Holder> =/let moved =/'
reject source-alias 's/let moved: Option<Holder>/let other: Option<Left> = before; let moved: Option<Holder>/'
reject late-owner 's/let moved: Option<Holder>/expire(before); let moved: Option<Holder>/'
reject late-lift 's/watch(moved);/let m: Option<Holder> = promote(before); watch(moved); watch(m);/'
reject implicit-discard 's/let moved: Option<Holder> = promote(before);/promote(before);/;/watch(moved);/d'
reject wildcard-arm 's/Some(h) => {/Some(_) => {/'
reject borrowed-capture 's/let n: u64 = close(h);/let n: u64 = count(\&h);/'
reject duplicate-close 's/let n: u64 = close(h);/let n: u64 = close(h); let z: u64 = close(h);/'
reject transposed 's/let moved: Option<Holder> = promote(before)/let moved: Option<Holder> = promote_right(before)/'
reject mutable-slot 's/fn main()/fn touch(v: \&mut Option<Holder>) {} fn main()/'
reject stored-owner 's/fn main()/struct Invalid { keep: Option<Holder> } fn main()/'
reject nested-owner 's/fn main()/#[linear] struct Invalid { keep: Option<Holder> } fn main()/'
reject scalar-return 's/fn main()/fn leak(t: Option<Left>) -> Option<Left> { t } fn main()/'
reject inner-empty 's/Some(Holder { field: Some(Err(y)) })/None/'
reject inner-wrong 's/Some(Err(y))/Some(Ok(y))/'
reject inner-duplicate 's/let tick: u64/let bad: u64 = release_left(t); let tick: u64/'
reject inner-failure 's/Err(_) => None/Err(_) => Some(Holder { field: Some(Ok(t)) })/'
reject outer-leak 's/let tick: u64/if time == 0 { return None; } let tick: u64/'
reject alias-extra 's/promote_via(before, \&code/promote_via(before, \&before/'
reject added-owner 's/input: Option<Left>, code: \&\[u8\]/input: Option<Left>, code: \&Option<Left>/'
echo "Optional linear wrappers passed with $n refusals."
