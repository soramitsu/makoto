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
    let full = vars.value(b"K", 3);
    match full {
        Some(bytes) => {
            assert bytes.len() == 3;
            assert bytes[0] == 97 && bytes[1] == 61 && bytes[2] == 98;
        }, None => { assert false; }
    }
    let short = vars.value(b"K", 2);
    match short { Some(_) => { assert false; }, None => {} }
    let empty = vars.value(b"Z", 0);
    match empty { Some(bytes) => { assert bytes.len() == 0; }, None => { assert false; } }
    let absent = vars.value(b"MISS", 0);
    match absent { Some(_) => { assert false; }, None => {} }
    let invalid = vars.value(b"X=Y", 4);
    match invalid { Some(_) => { assert false; }, None => {} }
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
"$driver" build-checked-locked "$tmp" "$tmp/pin" > "$tmp/driver.c"
cmp "$tmp/driver.c" "$tmp/checked.c"
# Ten snapshot examples and 94 declarations from std::bytes.
[ "$(grep -c '^example Snapshot::value(' "$tmp/input")" = 6 ]
[ "$(grep -c '^m_bool admitted=1;' "$tmp/checked.c")" = 104 ]
compile() {
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- -fsanitize=address,undefined -fno-sanitize-recover=all "$@"
    fi
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types "$@"
}
for mode in normal checked; do
    compile "$tmp/$mode.c" -o "$tmp/program"
    env -i PATH=/usr/bin:/bin K=a=b Z= "$tmp/program"
done
compile -DMAKOTO_TEST -DMAKOTO_REQUIRE_ALL_EXAMPLES "$tmp/checked.c" -o "$tmp/test"
env -i PATH=/usr/bin:/bin "$tmp/test"
for edit in 's/2) admits Some(/2) forbids Some(/' 's/1) forbids Some(/1) admits Some(/'; do
    sed "/^example Snapshot::value(/$edit" "$tmp/input" > "$tmp/invalid"
    if cmp -s "$tmp/input" "$tmp/invalid"; then exit 1; fi
    "$checked" < "$tmp/invalid" > "$tmp/inverted.c"
    compile -DMAKOTO_TEST -DMAKOTO_REQUIRE_ALL_EXAMPLES "$tmp/inverted.c" -o "$tmp/test"
    code=0
    env -i PATH=/usr/bin:/bin "$tmp/test" > "$tmp/rejected" 2>&1 || code=$?
    [ "$code" = 101 ] && grep -q 'Makoto runtime check failed' "$tmp/rejected" || exit 1
done
for edit in 's/uses env, alloc {/uses alloc {/' 's/uses env, alloc, time {/uses env, alloc {/' 's/pub fn get(/fn get(/' 's/let mut out/let out/' 's/vec_env_copy(\&mut data)/vec_env_copy(\&data)/'; do
    sed "$edit" "$tmp/input" > "$tmp/invalid"
    if cmp -s "$tmp/input" "$tmp/invalid"; then exit 1; fi
    code=0
    "$checked" < "$tmp/invalid" > "$tmp/invalid.c" 2> "$tmp/error" || code=$?
    [ "$code" = 1 ]
done
echo 'Snapshot, bounded lookup, method visibility, clock and effect controls passed.'
