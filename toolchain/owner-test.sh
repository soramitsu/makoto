#!/bin/sh
# Final owned-field transfers. No change to the rules for borrowing a
# member, making an ordinary copy or using the owner again.
set -eu
seed=${1:?supply the bootstrap compiler}
checked=${2:?supply its checked entry}
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-transfer.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

cat > "$work/base" <<'MKT'
struct State { n: u8 }
struct Packet { state: State, end: u8 }
fn read(s: &State) -> u8 { s.n }
fn increment(s: &mut State) { s.n += 1; }
MKT
cat "$work/base" > "$work/good"
cat >> "$work/good" <<'MKT'
fn package(x: u8) -> Packet {
    let mut s = State { n: x };
    increment(&mut s);
    Packet { end: read(&s), state: s }
}
fn final_owner() -> State { let s = State { n: 1 }; s }
fn main() {
    let owned = final_owner();
    assert owned.n == 1;
    let result_packet = package(41);
    assert result_packet.end == 42;
    assert result_packet.state.n == 42;
}
MKT
reject() {
    cat "$work/base" > "$work/bad"
    printf '%s\nfn main() {}\n' "$1" >> "$work/bad"
    code=0
    "$compiler" < "$work/bad" > "$work/bad.c" 2> "$work/err" || code=$?
    if [ "$code" != 1 ]; then echo "Unexpected transfer status $code in $1" >&2; exit 1; fi
}
for compiler in "$seed" "$checked"; do
    "$compiler" < "$work/good" > "$work/good.c"
    "${CC:-cc}" -std=c11 -O1 -Werror=return-type "$work/good.c" -o "$work/good.bin"
    "$work/good.bin"
    init='let s = State { n: 1 };'
    packet='Packet { state: s, end: 0 }'
    reject "fn f(s:&State)->Packet { $packet }"
    reject "fn f(s:&mut State)->Packet { $packet }"
    reject "fn f()->Packet { $init Packet { state: s, end: read(&s) } }"
    reject "fn f()->Packet { $init Packet { state: s, end: s.n } }"
    reject "fn f()->Packet { $init let copy = s; $packet }"
    reject "fn f()->Packet { $init let copy = $packet; $packet }"
    reject "fn f()->Packet { $init if true { $packet } else { $packet } }"
    reject "struct Pair { a: State, b: State } fn f()->Pair { $init Pair { a: s, b: s } }"
    reject "struct Different { n: u8 } fn f()->Packet { let s = Different { n: 1 }; $packet }"
    reject "fn f() { $init while false decreases 1 { let p = $packet; } }"
    reject "fn f()->Packet { $init let alias = &s; $packet }"
    reject "fn f(s:&State)->State { s }"
    reject "#[derive(Copy)] struct Bad { field: State } fn f()->Bad { $init Bad { field: s } }"
done
echo 'Final record transfer and 13 ownership refusal controls passed.'

if [ "$#" -eq 4 ]; then
    package=$3
    catalog=$4
    while read -r name total digest; do
        root=$catalog/$name
        "$package" freeze "$root" "$work/$name.lock"
        [ "$(cat "$work/$name.lock")" = "makoto-seed/1 sha256:$digest" ]
        "$package" locked "$root" "$work/$name.lock" > "$work/input"
        [ "$(grep -c '^#\[test\]' "$work/input")" = "$total" ]
        for compiler in "$seed" "$checked"; do
            "$compiler" < "$work/input" > "$work/test.c"
            "${CC:-cc}" -O2 -std=c11 -Werror=return-type -DMAKOTO_TEST "$work/test.c" -o "$work/test"
            "$work/test" </dev/null
        done
        echo "Both compilers passed the pinned $name closure ($total tests)."
    done <<'PINS'
hmac 8 a062cb7005d5fcbfb40288bf72b2df56c50615005e42ac4117f64313b8dff953
hkdf 11 48f59a4693374b154fc3f3536efca850802e7c2b6454c5a18f5bc1f7a462eaa5
PINS
fi
