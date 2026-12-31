#!/bin/sh
# A scalar ghost binding must outlive later updates without entering
# executable data or affecting its owner.
set -eu
regular=${1:?supply the regular compiler}
checked=${2:?supply the checked compiler}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-ghost-int.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/source" <<'MKT'
#[derive(Copy)]
struct Cursor { at: usize, signed: i64, ready: bool }

fn advance(cursor: &mut Cursor, count: usize) -> usize {
    ghost let first = cursor.at as int;
    ghost let initial = cursor.signed as int;
    ghost let extent = count as int;
    let mut i: usize = 0;
    while i < count
        invariant i <= count
        decreases count - i
    {
        ghost let before = cursor.at as int;
        cursor.at += 1;
        cursor.signed -= 1;
        i += 1;
        proof {
            assert before + 1 == cursor.at;
            assert first + i == cursor.at;
            assert initial == cursor.signed + i;
        }
    }
    proof {
        assert extent == count;
        assert first + extent == cursor.at;
    }
    cursor.at
}

fn main() uses io {
    let mut cursor = Cursor { at: 4, signed: -1, ready: true };
    ghost let saved = cursor.at as int;
    let size = advance(&mut cursor, 3);
    let next = advance(&mut cursor, 0);
    proof {
        assert saved == 4;
        assert cursor.signed == -4;
    }
    print_uint((size + next) as u64);
}
MKT
cat > "$tmp/field" <<'MKT'
mod data;
fn main() {
    let cursor = data::new();
    ghost let index = cursor.at as int;
    proof { assert index == 4; }
}
#file data
#[derive(Copy)]
pub struct Cursor { pub at: usize }
pub fn new() -> Cursor { Cursor { at: 4 } }
MKT
build() {
    set -- -std=c11 -pthread -Werror=return-type
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/client.c" -o "$tmp/client"
}
fail() { echo "Ghost integer snapshot failed ($1)" >&2; exit 1; }
modify() {
    sed "$1" "$tmp/source" > "$tmp/mutant"
    if cmp -s "$tmp/source" "$tmp/mutant"; then fail "missing $1"; fi
}
for tool in "$regular" "$checked"; do
    "$tool" < "$tmp/source" > "$tmp/client.c"
    build
    [ "$("$tmp/client")" = 14 ] || fail output
    "$tool" < "$tmp/field" > "$tmp/client.c"
    build
    "$tmp/client"
    sed 's/pub at:/at:/' "$tmp/field" > "$tmp/private"
    rc=0
    "$tool" < "$tmp/private" > "$tmp/refused.c" 2> "$tmp/error" || rc=$?
    [ "$rc" = 1 ] || fail "accepted a private field"
    n=1
    while IFS= read -r change; do
        modify "$change"
        rc=0
        "$tool" < "$tmp/mutant" > "$tmp/refused.c" 2> "$tmp/error" || rc=$?
        [ "$rc" = 1 ] || fail "accepted $change"
        n=$((n + 1))
    done <<'CHANGES'
s/ghost let saved/let saved/
s/ghost let first/ghost let mut first/
s/ghost let first/ghost let cursor/
s/ghost let first/ghost let initial/
s/= cursor.at as int;/= cursor.unknown as int;/
s/= cursor.at as int;/= cursor.ready as int;/
s/= cursor.at as int;/= absent.at as int;/
s/= cursor.at as int;/= cursor as int;/
s/= cursor.at as int;/= cursor.at as usize;/
s/= count as int;/= first as usize;/
s/= cursor.at as int;/= cursor.at as int + 1;/
s/= cursor.at as int;/= cursor.at() as int;/
s/let size =/let leaked = saved; let size =/
s/let size =/let leaked: usize = saved as usize; let size =/
s/let size =/saved = 0; let size =/
s/let size =/if saved == 4 { print_uint(0); } let size =/
s/, 3);/, saved);/
s/    cursor.at$/    first as usize/
s/    cursor.at$/    first/
s/assert extent == count;/assert before == count;/
s/assert saved == 4;/assert initial == 4;/
CHANGES
    traps=0
    for change in 's/assert saved == 4;/assert saved == 7;/' 's/assert extent == count;/assert extent > count;/' 's/assert before + 1 ==/assert before ==/' 's/assert initial ==/assert initial !=/';do
        modify "$change"
        "$tool" < "$tmp/mutant" > "$tmp/client.c"
        build
        rc=0
        "$tmp/client" > "$tmp/result" 2> "$tmp/error" || rc=$?
        [ "$rc" -eq 101 ] || fail "did not trap $change"
        traps=$((traps + 1))
    done
done
echo "Scalar ghost snapshots passed both modes, $traps traps and $n refusals."

