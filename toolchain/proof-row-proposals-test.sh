#!/bin/sh
# A proposal binds closed proof rows and a model before checking contracts.
set -eu
test "$#" -gt 0
ulimit -c 0
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-proof-row-proposals.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/input" <<'MKT'
mod rows;
fn main() {}
#file rows
fn inspect(out: &mut [Band], ghost v: Seq<Visit>, ghost b: Seq<Band>, ghost m: Model, ghost limit: int) -> Model
    requires 0 <= limit && v.len() == b.len() && b.len() <= limit
    ensures out.len() == old(out).len() && result.status == m.status
    ensures v.len() == 0 || (v[0].saved == b[0] && v[0].state == m.status)
{
    Model { status: 0 }
}
example inspect([] => [], [], [], Model { status: 0 }, 0) admits Model { status: 0 };
example inspect([] => [], [], [], Model { status: 7 }, 0) forbids Model { status: 0 };
example inspect([] => [],
    [Visit { state: 3, saved: Band { lo: 2, hi: 7 } }],
    [Band { lo: 2, hi: 7 }], Model { status: 3 }, 1) admits Model { status: 3 };
#spec rows
#[derive(Copy)]
pub struct Band { pub lo: usize, pub hi: usize }
#[derive(Copy)]
pub struct Visit { pub state: usize, pub saved: Band }
#[derive(Copy)]
pub struct Model { pub status: usize }
MKT
build() {
    "$tool" < "$1" > "$work/code.c"
    test "$(grep -c '^m_bool admitted=1;' "$work/code.c")" = 3
    test "$(grep -c '^zrestore(proposal_base);' "$work/code.c")" = 3
    set -- -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types \
        -DMAKOTO_TEST -DMAKOTO_REQUIRE_ALL_EXAMPLES
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/code.c" -o "$work/app"
}
edit() {
    sed "$1" "$work/input" > "$work/bad"
    if cmp -s "$work/input" "$work/bad"; then echo "Edit missing $1" >&2; exit 1; fi
}
for tool do
    build "$work/input"
    "$work/app"
    for change in 's/\[\], \[\], Model/[], Model/' \
        's/\[\], \[\], Model/[], [], [], Model/' \
        's/\[\], \[\], Model/[] => [], [], Model/' \
        's/\[\], \[\], Model/[], [] => [], Model/' \
        's/\[\], \[\], Model/v, [], Model/' \
        's/\[\], \[\], Model/[v], [], Model/' \
        's/\[\], \[\], Model/[], [out[0]], Model/' \
        's/\[\], \[\], Model/[Band { lo: 2, hi: 7 }], [], Model/' \
        's/\[\], \[\], Model/[], [Model { status: 0 }], Model/' \
        's/\[\], \[\], Model/[], [false], Model/' \
        's/\[\], \[\], Model/[], [Band { lo: m.status, hi: 7 }], Model/' \
        's/Model { status: 7 }/m/' \
        's/Model { status: 7 }/Model { status: m.status }/' \
        's/Model { status: 7 }/Model { status: false }/' \
        's/Model { status: 7 }/Band { lo: 0, hi: 1 }/' \
        's/Model { status: 7 }/Model { status: 7 } => Model { status: 0 }/' \
        's/Model { status: 7 }/Model { wrong: 7 }/' \
        's/saved: Band { lo: 2/saved: Band { lo: out[0].lo/' \
        's/saved: Band { lo: 2, hi: 7 }/saved: Model { status: 2 }/' \
        's/ghost v: Seq<Visit>/v: Seq<Visit>/' \
        's/ghost b: Seq<Band>/ghost b: \&[Band]/' \
        's/ghost limit: int/ghost limit: u64/' \
        's/^    Model { status: 0 }/    m/'; do
        edit "$change"
        rc=0
        "$tool" < "$work/bad" > "$work/output.c" 2>"$work/log" || rc=$?
        if [ "$rc" != 1 ] || ! grep -q '^#error Makoto translation failed' "$work/output.c"; then
            echo "Expected rejection for $change ($rc)" >&2
            exit 1
        fi
    done
    for change in 's/forbids Model/admits Model/' \
        's/admits Model { status: 0/forbids Model { status: 0/' \
        's/status: 3 }, 1)/status: 3 }, 0)/' \
        's/Model { status: 7 }, 0/Model { status: 7 }, -1/' \
        's/Visit { state: 3/Visit { state: 4/' \
        's/saved: Band { lo: 2/saved: Band { lo: 3/' \
        's/\[Band { lo: 2/[Band { lo: 3/' \
        's/admits Model { status: 3/admits Model { status: 2/'; do
        edit "$change"
        build "$work/bad"
        rc=0
        "$work/app" > "$work/out" 2>"$work/err" || rc=$?
        if [ "$rc" != 101 ] || ! grep -q 'Makoto runtime check failed' "$work/err"; then
            echo "Expected fault for $change ($rc)" >&2
            exit 1
        fi
    done
done
echo 'proof-row-proposals-test passed with three proposals, 23 refusals and eight traps.'
