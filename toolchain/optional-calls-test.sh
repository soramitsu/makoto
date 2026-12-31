#!/bin/sh
# A branch selecting the tag of an optional scalar must evaluate its
# call once. The RHS of a short circuit must remain unevaluated.
set -eu
ulimit -c 0
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-option-test.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/source" <<'MKT'
fn lookup(tally: &mut [usize; 1], present: bool) -> Option<usize> {
    tally[0] += 1;
    if !present { return None; }
    Some(17)
}
fn decide(tally: &mut [usize; 1], enabled: bool, present: bool) -> bool {
    enabled && (match lookup(&mut tally, present) { Some(_) => true, None => false, })
}
fn missing(tally: &mut [usize; 1], present: bool) -> bool {
    match lookup(&mut tally, present) { None => true, Some(_) => false, }
}
fn main() -> u8 {
    let mut n: [usize; 1] = [0; 1];
    if decide(&mut n, false, true) || n[0] != 0 { return 1; }
    if !decide(&mut n, true, true) || n[0] != 1 { return 2; }
    if decide(&mut n, true, false) || n[0] != 2 { return 3; }
    if !missing(&mut n, false) || n[0] != 3 { return 4; }
    if missing(&mut n, true) || n[0] != 4 { return 5; }
    0
}
MKT
reject() {
    sed "$1" "$work/source" > "$work/bad"
    if cmp -s "$work/bad" "$work/source"; then exit 1; fi
    rc=0
    "$tool" < "$work/bad" > "$work/bad.c" 2> "$work/error" || rc=$?
    test "$rc" = 1
    grep -q 'unsupported or invalid' "$work/error"
}
test "$#" -gt 0
for tool do
    "$tool" < "$work/source" > "$work/test.c"
    build() {
        set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types
        if [ "${SANITIZE:-0}" = 1 ]; then
            set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
        fi
        "${CC:-cc}" "$@" "$work/test.c" -o "$work/test"
    }
    build
    "$work/test"
    reject 's/Some(_) => true/Some(unknown) => true/'
    reject 's/Some(_) => true/Some() => true/'
    reject 's/Some(_) => true/None => true/'
    reject 's/Some(_) => true, None => false/Some(_) => true/'
    reject 's/None => false/None => 4/'
    reject 's/lookup(\&mut tally, present)/lookup(\&mut tally, 17)/'
    reject 's/Some(_) => true/Ok(_) => true/'
done
echo 'Checked optional call counts, short circuit, reversed arms and seven rejected edits.'
