#!/bin/sh
# Count releases across exchanges, loop exits, error returns and reuse.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-resource.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
regular=$1
checked=$2
fail() { echo "Optional resource failed ($1)" >&2; exit 1; }
cat > "$tmp/main" <<'MKT'
#[linear]
struct Ticket { handle: u64 }
#[derive(Copy)]
struct State { broken: bool, draining: bool }
fn finish(c: Ticket) -> u64 uses io {
    let Ticket { handle } = c;
    print_uint(handle);
    handle
}
fn inspect(c: &Ticket) -> u64 {
    c.handle
}
fn shutdown(live: Option<Ticket>) uses io {
    match live {
        Some(s) => {
            let r: u64 = finish(s);
        }
        None => {}
    }
}
fn keep_or_close(live: &mut Option<Ticket>, s: Ticket, l: &State) uses io {
    if l.broken || l.draining {
        let r: u64 = finish(s);
        return;
    }
    let prev: Option<Ticket> = mem_replace(&mut live, Some(s));
    shutdown(prev);
}
fn reuse(live: &mut Option<Ticket>, l: &State) -> u64 uses io {
    let cur: Option<Ticket> = mem_replace(&mut live, None);
    match cur {
        Some(s) => {
            let mut usable: bool = !l.broken && !l.draining;
            if usable {
                usable = inspect(&s) > 0;
            }
            if usable {
                let o: u64 = inspect(&s);
                keep_or_close(&mut live, s, &l);
                return o;
            }
            let r: u64 = finish(s);
        }
        None => {}
    }
    0
}
#[derive(Copy)]
struct Fault { code: u64 }
fn open_ticket(id: u64) -> Result<Ticket,Fault> {
    if id == 0 { return Err(Fault { code: 91 }); }
    Ok(Ticket { handle: id })
}
fn contribute(live: &mut Option<Ticket>, id: u64, state: &State) -> u64 uses io {
    let opened: Result<Ticket,Fault> = open_ticket(id);
    match opened {
        Err(e) => e.code,
        Ok(t) => {
            let got: u64 = inspect(&t);
            keep_or_close(&mut live, t, &state);
            got
        }
    }
}
fn main() uses io {
    let mut live: Option<Ticket> = None;
    let good: State = State { broken: false, draining: false };
    let bad: State = State { broken: true, draining: false };
    let mut n: u64 = 0;
    while n < 6
        decreases 6 - n
    {
        n += 1;
        if n == 3 { continue; }
        if n == 6 { break; }
        let x: Ticket = Ticket { handle: n };
        keep_or_close(&mut live, x, &good);
        let r: u64 = reuse(&mut live, &good);
        assert r == n;
    }
    let got: u64 = reuse(&mut live, &bad);
    let extra: Ticket = Ticket { handle: 7 };
    keep_or_close(&mut live, extra, &bad);
    let last: Ticket = Ticket { handle: 8 };
    keep_or_close(&mut live, last, &good);
    let ok: u64 = contribute(&mut live, 9, &good);
    let failed: u64 = contribute(&mut live, 0, &good);
    shutdown(live);
    assert ok == 9;
    assert failed == 91;
}
MKT

build() {
    "$1" < "$2" > "$tmp/client.c" || fail "$2"
    set -- -std=c11 -g -Werror=return-type
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/client.c" -o "$tmp/client"
}
for compiler in "$regular" "$checked"; do
    build "$compiler" "$tmp/main"
    trace=$("$tmp/client") || fail execution
    [ "$trace" = 1245789 ] || fail "close order $trace"
done

refused=0
reject() {
    sed "$1" "$tmp/main" > "$tmp/case"
    if cmp -s "$tmp/case" "$tmp/main"; then fail "unchanged $1"; fi
    for compiler in "$regular" "$checked"; do
        rc=0
        "$compiler" < "$tmp/case" > "$tmp/program.c" 2> "$tmp/err" || rc=$?
        [ "$rc" = 1 ] || fail "$compiler accepted $1"
    done
    refused=$((refused+1))
}
reject '/shutdown(live);/d'
reject 's/shutdown(live);/shutdown(live); shutdown(live);/'
reject 's/shutdown(live);/if true { shutdown(live); }/'
reject 's/shutdown(live);/if false { return; } shutdown(live);/'
reject 's/shutdown(live);/shutdown(live); let r = reuse(\&mut live, \&good);/'
reject 's/shutdown(live);/live = None; shutdown(live);/'
reject 's/shutdown(live);/let other: Option<Ticket> = live; shutdown(other); shutdown(live);/'
reject 's/if n == 3 { continue; }/if n == 3 { return; }/'
reject 's/if n == 3 { continue; }/if n == 3 { shutdown(live); continue; }/'
reject 's/if n == 6 { break; }/if n == 6 { shutdown(live); break; }/'
reject 's/let mut live:/let live:/'
reject 's/let mut live: Option<Ticket> = None;/let mut live: Option<Ticket> = Some(Ticket { handle: 4 });/'
reject 's/shutdown(prev);/shutdown(prev); shutdown(prev);/'
reject '/shutdown(prev);/d'
reject 's/shutdown(prev);/if true { shutdown(prev); }/'
reject 's/shutdown(prev);/shutdown(live);/'
reject 's/Some(s));/Some(s)); let r: u64 = finish(s);/'
reject 's/Some(s));/None);/'
reject 's/mem_replace(\&mut live, Some(s))/mem_replace(\&live, Some(s))/'
reject 's/mem_replace(\&mut live, Some(s))/mem_replace(\&mut live, Some(Ticket { handle: 4 }))/'
reject 's/^        return;$/        if l.broken { return; }/'
reject '/^        let r: u64 = finish(s);$/d'
reject 's/Some(s) => {/Some(_) => {/'
reject 's/let r: u64 = finish(s);/let r: u64 = inspect(\&s);/'
reject 's/let r: u64 = finish(s);/if true { let r: u64 = finish(s); }/'
reject 's/let r: u64 = finish(s);/let r: u64 = finish(s); let p = inspect(\&s);/'
reject 's/let r: u64 = finish(s);/let r: u64 = finish(s); let x = finish(s);/'
reject 's/return o;/if usable { return o; }/'
reject 's/return o;/let w: u64 = inspect(\&s); return o;/'
reject 's/match cur {/if true { return 0; } match cur {/'
reject 's/match cur {/shutdown(cur); match cur {/'
reject 's/None => {}/Some(y) => { let n = finish(y); }/'
reject 's/keep_or_close(\&mut live, t, \&state);/let w: u64 = inspect(\&t);/'
reject 's/keep_or_close(\&mut live, t, \&state);/keep_or_close(\&mut live, t, \&state); let y = finish(t);/'
reject 's/keep_or_close(\&mut live, x, \&good);/keep_or_close(\&mut live, x, \&good); let dup = finish(x);/'
reject 's/keep_or_close(\&mut live, x, \&good);/keep_or_close(\&mut live, last, \&good);/'
reject 's/fn main()/struct Invalid { slot: Option<Ticket> } fn main()/'
reject 's/fn main()/fn unclosed(x: Option<Ticket>) {} fn main()/'
reject 's/fn main()/fn leak(x: Option<Ticket>) -> Option<Ticket> { x } fn main()/'
reject 's/fn main()/fn alias(x: \&Option<Ticket>) {} fn main()/'
reject 's/fn main()/fn copied(x: \&mut Option<Ticket>) { let y: \&mut Option<Ticket> = x; } fn main()/'
reject 's/fn main()/fn hidden(x: u64, y: Option<Ticket>) {} fn main()/'
reject 's/fn main()/fn nested(x: Option<Option<Ticket>>) {} fn main()/'
echo "Optional linear resources passed in both modes, seven releases and $refused refusals."

