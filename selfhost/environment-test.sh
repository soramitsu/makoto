#!/bin/sh
# All host tests have a synthetic environment. Lookup is also exercised
# directly on duplicate entries and a truncated snapshot.
set -eu
driver=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-snapshot.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$tmp/src"
cat > "$tmp/Kamotsu.toml" <<'EOF'
[package]
name = "snapshot_case"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.2.0"
[capabilities]
env = true
time = true
alloc = true
EOF
cat > "$tmp/src/main.mkt" <<'EOF'
use std::env::snapshot;
use std::env::Snapshot;
fn read_snapshot() -> Result<(), AllocError> uses env, alloc {
    let vars: Snapshot = snapshot()?;
    let mut out = [7u8; 2];
    let status1: i64 = vars.get(b"K", &mut out);
    assert status1 == 3;
    assert out[0] == 97 && out[1] == 61;
    let status2: i64 = vars.get(b"MISS", &mut out);
    assert status2 == -2;
    let status3: i64 = vars.get(b"Z", &mut out);
    assert status3 == 0;
    let status4: i64 = vars.get(b"", &mut out);
    assert status4 == -22;
    let status5: i64 = vars.get(b"X=Y", &mut out);
    assert status5 == -22;
    let status6: i64 = vars.get(b"X\0Y", &mut out);
    assert status6 == -22;
    assert out[0] == 97 && out[1] == 61;
    Ok(())
}
fn main() uses env, alloc, time {
    let ok: Result<(), AllocError> = read_snapshot();
    match ok { Ok(_) => {}, Err(_) => { assert false; } }
    let mut out = [7u8; 2];
    let status7: i64 = env_lookup(b"K=A\0K=B\0", b"K", &mut out);
    assert status7 == 1;
    assert out[0] == 65 && out[1] == 7;
    let status8: i64 = env_lookup(b"K=C", b"K", &mut out);
    assert status8 == -2;
    assert out[0] == 65 && out[1] == 7;
    let ns: i64 = os_steady_ns();
    assert ns >= 0;
}
EOF
"$driver" freeze "$tmp" "$tmp/pin"
"$driver" locked "$tmp" "$tmp/pin" > "$tmp/input"
"$driver" build-locked "$tmp" "$tmp/pin" > "$tmp/normal.c"
"$checked" < "$tmp/input" > "$tmp/checked.c"
[ "$(grep -c '^m_bool admitted=1;' "$tmp/checked.c")" = 4 ]
for mode in normal checked; do
    "${CC:-cc}" -std=c11 -Werror=return-type "$tmp/$mode.c" -o "$tmp/program"
    env -i PATH=/usr/bin:/bin K=a=b Z= "$tmp/program"
done
"${CC:-cc}" -std=c11 -Werror=return-type -DMAKOTO_TEST "$tmp/checked.c" -o "$tmp/test"
env -i PATH=/usr/bin:/bin "$tmp/test"
for edit in 's/uses env, alloc {/uses alloc {/' 's/uses env, alloc, time {/uses env, alloc {/' 's/pub fn get(/fn get(/' 's/let mut out/let out/' 's/vec_env_copy(\&mut data)/vec_env_copy(\&data)/'; do
    sed "$edit" "$tmp/input" > "$tmp/invalid"
    if cmp -s "$tmp/input" "$tmp/invalid"; then exit 1; fi
    code=0
    "$checked" < "$tmp/invalid" > "$tmp/invalid.c" 2> "$tmp/error" || code=$?
    [ "$code" = 1 ]
done
echo 'Snapshot, bounded lookup, method visibility, clock and effect controls passed.'
