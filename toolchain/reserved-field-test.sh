#!/bin/sh
# Only the exact capacity contract licenses the first field push.
set -eu
test "$#" -ge 1
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-reserved-field.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
ulimit -c 0
cat > "$tmp/input" <<'MKT'
struct Pool { ends: Vec<usize>, other: Vec<usize> }
fn append(p: &mut Pool, n: usize)
    requires p.ends.len() < capacity(p.ends)
    ensures p.ends.len() == old(p).ends.len() + 1
{
    vec_push(&mut p.ends,n);
}
fn main() -> u8 uses alloc {
    let mut p = Pool { ends: vec_new(), other: vec_new() };
    let room = vec_try_reserve(&mut p.ends,1);
    if !room { return 1; }
    append(&mut p,19);
    if p.ends.len() != 1 || p.ends[0] != 19 || p.other.len() != 0 { return 2; }
    0
}
MKT
build() {
    "$tool" < "$1" > "$tmp/test.c"
    set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all; fi
    "${CC:-cc}" "$@" "$tmp/test.c" -o "$tmp/test"
}
for tool do
    build "$tmp/input"
    "$tmp/test"
    for edit in 's/capacity(p.ends)/capacity(p.other)/' \
        's/p.ends.len() </p.other.len() </' \
        's/len() </len() <=/' \
        's/len() </len() ==/' \
        's/< capacity(p.ends)/< capacity(p.ends) || true/' \
        's/vec_push(\&mut p.ends/vec_push(\&mut p.other/' \
        's/vec_push(\&mut p.ends,n);/vec_push(\&mut p.ends,n); vec_push(\&mut p.ends,n);/' \
        's/p: \&mut Pool/p: \&Pool/' \
        '/requires/d'
    do
        sed "$edit" "$tmp/input" > "$tmp/bad"
        if cmp -s "$tmp/input" "$tmp/bad" || "$tool" < "$tmp/bad" > "$tmp/bad.c" 2> "$tmp/err"; then
            echo "Invalid capacity guard accepted for $edit" >&2
            exit 1
        fi
    done
    sed 's/let room = vec_try_reserve(.*);/let room = true;/' "$tmp/input" > "$tmp/bad"
    build "$tmp/bad"
    rc=0
    "$tmp/test" > "$tmp/trap" 2>&1 || rc=$?
    test "$rc" = 101
done
echo 'Checked reserved field writes, nine refusals and the live capacity check.'
