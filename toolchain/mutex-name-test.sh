#!/bin/sh
# A slice length query has no call edge to an unrelated free function.
# An expanded user method still needs ordinary mutex effect checks.
set -eu
regular=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-mutex-name.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/query" <<'MKT'
mod collision;
struct State { value: u64 }
fn read(s: &mut State) -> usize {
    let bytes: [u8; 3] = [1, 2, 3];
    let n: usize = bytes.len();
    n
}
fn main() uses thread {
    let m = Mutex::new(State { value: 1 });
    let actual: usize = m.with_lock(|s: &mut State| read(&mut s));
    assert actual == 3;
}
#file collision
pub fn len(v: &[u8]) -> usize uses io { println(); v.len() }
MKT
cat > "$work/method" <<'MKT'
struct State { value: u64 }
impl State {
    pub fn len(&self) -> usize uses io { println(); 17 }
}
fn read(s: &mut State) -> usize uses io {
    let n: usize = s.len();
    n
}
fn main() uses thread, io {
    let m = Mutex::new(State { value: 1 });
    let actual: usize = m.with_lock(|s: &mut State| read(&mut s));
    assert actual == 17;
}
MKT
sed 's/ -> usize uses io/ -> usize/g;s/println(); //' "$work/method" > "$work/pure"
sed 's/bytes.len()/collision::len(\&bytes)/;s/State) -> usize {/State) -> usize uses io {/;s/uses thread {/uses thread, io {/' "$work/query" > "$work/qualified"
sed 's/bytes.len()/bytes.len(3)/' "$work/query" > "$work/argument"
sed 's/bytes.len()/bytes.len() + collision::len(\&bytes)/;s/State) -> usize {/State) -> usize uses io {/;s/uses thread {/uses thread, io {/' "$work/query" > "$work/mixed"
for compiler in "$regular" "$checked"; do
    for input in query pure; do
        "$compiler" < "$work/$input" > "$work/app.c"
        if [ "$input" = pure ]; then
            grep -Eq '= f_[0-9]+___mk_State_mlen\(' "$work/app.c"
        fi
        set -- -std=c11 -pthread -Werror=return-type -Werror=incompatible-pointer-types
        if [ "${SANITIZE:-0}" = 1 ]; then
            set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
        fi
        "${CC:-cc}" "$@" "$work/app.c" -o "$work/app"
        "$work/app" > "$work/out"
        test ! -s "$work/out"
    done
    for input in method qualified argument mixed; do
        rc=0
        "$compiler" < "$work/$input" > "$work/bad.c" 2> "$work/log" || rc=$?
        test "$rc" = 1
        grep -q 'unsupported or invalid source' "$work/log"
        if [ "$input" != argument ]; then
            grep -F 'm.with_lock' "$work/log" > /dev/null
        fi
    done
done
echo 'Storage queries and user methods passed both modes and eight refusal checks.'
