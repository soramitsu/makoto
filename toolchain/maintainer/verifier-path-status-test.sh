#!/bin/sh
# The frozen S0 release verified all five claims. This digest pins the
# observer's complete ordered Ukehi statements, including both link
# length subtractions and the signed status range of each host result.
set -eu
derive=${1:?expected makoto-derive}
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-path-status.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C
cat > "$work/source" <<'MKT'
fn create(path: &[u8]) -> bool uses fs
    ensures result
{
    let created = os_mkdir(&path, path.len());
    return created <= 0;
}

fn remove(path: &[u8], n: usize) -> bool uses fs
    ensures result
{
    let removed = os_unlink(&path, n);
    return removed <= 0;
}

fn publish(src: &[u8], dst: &[u8], n: usize, m: usize) -> bool uses fs
    requires n > 0 && m > 0
    ensures result
{
    let linked = os_link(&src, n - 1, &dst, m - 1);
    return linked <= 0;
}

fn main() {}
MKT
"$derive" inventory-full "$work/source" > "$work/inventory"
if command -v sha256sum >/dev/null 2>&1; then
    hash=$(sha256sum < "$work/inventory")
else
    hash=$(shasum -a 256 < "$work/inventory")
fi
test "${hash%% *}" = 573a1fa20b1b0f766de84bbdf648d2acda89f7254c3f40532de68cc9e4d093d3
"$derive" replay-stream "$work/source" > "$work/replayed"
grep -q '^makoto-stream-replay/1 5 sha256:' "$work/replayed"

# This old non-strict version-2 qualification included only retained.
# The same source and original digest must continue to replay.
{
    echo 'fn retained(x: usize) -> usize ensures result == x { return x; }'
    cat "$work/source"
} > "$work/mixed"
cat > "$work/pin" <<'PIN'
makoto-qualified-statements/2
input 549132ab9e978bbdd0d8bd31a6577d6be22d06951f6303634bac89a97f6e700d
statements d2a034b793afa153a5c3a8ae0cbbb92d58df9f6b1a64de478b1e2602bb6e122d
count 1
PIN
"$derive" qualified "$work/mixed" "$work/pin" > "$work/old"
grep -q '^1 qualified source obligations verified\.$' "$work/old"

refuse() {
    sed "$1" "$work/source" > "$work/changed"
    if cmp -s "$work/source" "$work/changed"; then exit 1; fi
    rc=0
    "$derive" replay-stream "$work/changed" > "$work/out" 2> "$work/err" || rc=$?
    test "$rc" = 1
    test ! -s "$work/out"
    grep -q "^Cannot $2" "$work/err"
}

refuse 's/created <= 0/created < 0/' 'establish main::create'
refuse 's/removed <= 0/removed >= 0/' 'establish main::remove'
refuse 's/linked <= 0/linked > 0/' 'establish main::publish'
refuse 's/requires n > 0 && m > 0/requires m > 0/' 'establish main::publish'
refuse 's/requires n > 0 && m > 0/requires n > 0/' 'establish main::publish'
refuse 's/os_mkdir(\&path, path.len())/os_mkdir(\&path)/' 'translate body main::create'
refuse 's/os_unlink(\&path, n)/os_unlink(n, \&path)/' 'translate body main::remove'
refuse 's/\&dst, m - 1/m - 1, \&dst/' 'translate body main::publish'
refuse 's/\&dst, m - 1/\&dst/' 'translate body main::publish'
printf '%s\n' 'Verified path statuses, both link lengths, legacy qualification and nine refusal cases.'
