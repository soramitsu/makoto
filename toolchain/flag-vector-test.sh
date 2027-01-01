#!/bin/sh
# The slot layout is shared with machine words. Only a bool may be
# written to a flag vector and a read must still have boolean type.
set -eu
test "$#" -gt 0
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-flag-vector.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
ulimit -c 0
cat > "$tmp/source" <<'MKT'
fn run(n: usize) -> Option<bool> uses alloc {
    let mut flags: Vec<bool> = vec_new();
    for i in 0usize..n {
        let room = vec_try_reserve(&mut flags,1);
        if !room { return None; }
        vec_push(&mut flags,false);
    }
    if flags.len() != n || n < 2 { return None; }
    if flags[1] { return None; }
    flags[1] = true;
    let flag = flags[1];
    if !flag { return None; }
    let moved = vec_remove(&mut flags,1);
    if !moved || flags.len() != n-1 { return None; }
    Some(!flags[0])
}
fn main() -> u8 uses alloc {
    if run(0) != None || run(1) != None { return 1; }
    if run(2) != Some(true) || run(128) != Some(true) { return 2; }
    0
}
MKT
build() {
    "$tool" < "$1" > "$tmp/client.c"
    set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all; fi
    "${CC:-cc}" "$@" "$tmp/client.c" -o "$tmp/check"
}
for tool do
    build "$tmp/source"
    "$tmp/check"
    for edit in 's/flags,false/flags,1usize/' 's/flags\[1\] = true/flags[1] = 0/' 's/flags\[1\] = true/flags[1] ^= true/' \
        's/flags\[1\] = true/flags[1] += 1/' 's/if !flag {/if flag + 1 > 0 {/' \
        's/let mut flags/let flags/' 's/if flags\[1\]/let alias: Vec<bool> = flags; if flags[1]/' \
        's/let flag =/let flag: usize =/' 's/let moved =/let moved: usize =/' '/fn run/s/ uses alloc//'
    do
        sed "$edit" "$tmp/source" > "$tmp/bad"
        if cmp -s "$tmp/source" "$tmp/bad" || "$tool" < "$tmp/bad" > "$tmp/bad.c" 2> "$tmp/err"; then
            echo "Expected refusal for $edit" >&2
            exit 1
        fi
        grep -q 'unsupported or invalid' "$tmp/err"
    done
    for edit in 's/if flags\[1\]/if flags[n]/' 's/flags\[1\] = true/flags[n] = true/' '/let moved/s/flags,1)/flags,n)/'
    do
        sed "$edit" "$tmp/source" > "$tmp/bad"
        if cmp -s "$tmp/bad" "$tmp/source"; then exit 1; fi
        build "$tmp/bad"
        rc=0
        "$tmp/check" 2> "$tmp/err" || rc=$?
        test "$rc" = 101
    done
done
echo 'Checked boolean vector pushes, writes, reads, removal, ten refusals and three bounds traps.'
