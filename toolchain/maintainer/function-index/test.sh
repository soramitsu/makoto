#!/bin/sh
set -eu
out=${1:?expected the build directory}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
host=$here/../..
tmp=$(mktemp -d "$out/cases.XXXXXXXX")
TMPDIR=$(CDPATH='' cd "$tmp" && pwd -P)
export TMPDIR
echo "Differential test files in $tmp"
build_client() {
    "${CC:-cc}" -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types "$1" -o "$2"
}
compare_translation() {
    for tool in baseline compiler; do
        rc=0
        "$out/$tool" < "$1" > "$tmp/$tool.c" 2> "$tmp/$tool.err" || rc=$?
        if [ "$rc" -ne "$2" ]; then
            echo "Unexpected $tool status $rc for $1" >&2
            cat "$tmp/$tool.err" >&2
            exit 1
        fi
    done
    cmp "$tmp/baseline.c" "$tmp/compiler.c"
    cmp "$tmp/baseline.err" "$tmp/compiler.err"
    if [ "$2" = 0 ]; then test ! -s "$tmp/compiler.err"
    else test -s "$tmp/compiler.err"; fi
}
run_client() {
    compare_translation "$1" 0
    build_client "$tmp/compiler.c" "$tmp/client"
    "$tmp/client"
}
reject_edit() {
    sed "$2" "$1" > "$tmp/bad.mkt"
    if cmp -s "$1" "$tmp/bad.mkt"; then echo "Missing mutation $2" >&2; exit 1; fi
    compare_translation "$tmp/bad.mkt" 1
}

# Four slots including the header. aa, ae and ai hash to the same
# bucket and start with the same byte. The last spelling is absent.
cat > "$tmp/collision.mkt" <<'MKT'
fn main() { assert aa() == 4; assert ae() == 9; }
fn aa() -> u8 { 4 }
fn ae() -> u8 { 9 }
MKT
run_client "$tmp/collision.mkt"
reject_edit "$tmp/collision.mkt" 's/assert ae()/assert ai()/'
reject_edit "$tmp/collision.mkt" 's/fn ae()/fn aa()/'

# Four metadata pairs must move up by four words. The source and
# destination overlap, and both the first and last pairs are needed.
cat > "$tmp/rows.mkt" <<'MKT'
const FIRST: u8 = 2;
const LAST: u8 = 7;
type Row = [u8; 2];
#[derive(Copy)]
struct Sample { tag: u8 }
fn main() {
    let row: Row = [FIRST, LAST];
    let item = Sample { tag: row[1] };
    assert row[0] == 2;
    assert item.tag == 7;
}
MKT
run_client "$tmp/rows.mkt"
run_client "$here/scopes.mkt"
reject_edit "$here/scopes.mkt" 's/left::read()/left::hidden()/'
reject_edit "$here/scopes.mkt" 's/right::read()/unknown::read()/'
reject_edit "$here/scopes.mkt" '/^use right::read;/d'
reject_edit "$here/scopes.mkt" 's/use right::read;/use right::read; use left::read;/'
reject_edit "$here/scopes.mkt" 's/use right::read;/use right::read; use right::read;/'
reject_edit "$here/scopes.mkt" 's/pub fn fetch() -> u8 { read() }/pub fn fetch() -> u8 { read(1) }/'
echo 'Collision, overlapping metadata, scope and eight refusal comparisons passed.'

compare_translation "$here/workload.mkt" 0
build_client "$tmp/compiler.c" "$out/workload"
for mode in p m f o; do
    printf %s "$mode" | "$out/workload" > "$tmp/$mode.mkt"
    run_client "$tmp/$mode.mkt"
done
# Force the original empty-catalog fallback. The second main is an
# early duplicate, so the control does not require a full lexical build.
cat "$tmp/m.mkt" "$tmp/m.mkt" > "$tmp/two"
cat "$tmp/two" "$tmp/two" > "$tmp/four"
{ echo 'fn main() {}'; cat "$tmp/four" "$tmp/four"; } > "$tmp/eight"
compare_translation "$tmp/eight" 1
echo 'Call trees, exact capacity, linear and lexical fallback checks passed.'

# These independent suites use their own temporary directories. Wait
# for all of them and propagate any failure to the build.
pids=''
for suite in record-index indexed-section companion-import later-import qualified-header; do
    sh "$host/$suite-test.sh" "$out/compiler" "$out/checked" &
    pids="$pids $!"
done
status=0
for pid in $pids; do
    wait "$pid" || status=1
done
exit "$status"
