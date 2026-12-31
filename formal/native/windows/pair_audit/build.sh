#!/bin/sh
# Build the interpreter audit of the Windows entries.
#   build.sh COMPILER NEW_PROGRAM
set -eu
[ "$#" = 2 ] || { echo "usage: build.sh COMPILER NEW_PROGRAM" >&2; exit 2; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../../.." && pwd -P)
case $1 in /*) compiler=$1 ;; *) compiler=$PWD/$1 ;; esac
case $2 in /*) out=$2 ;; *) out=$PWD/$2 ;; esac
tmp=$(mktemp -d "${TMPDIR:-/tmp}/pair-audit.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

# The interpreter reads the standard input of its process. These copies take
# the bytes from the state of the run instead and count the reads. They
# change nothing else. `replace FILE OLD NEW` changes the one place that has
# this text.
replace() {
    awk -v old="$2" -v new="$3" '
        { at = index($0,old) }
        at { $0 = substr($0,1,at-1) new substr($0,at+length(old)); n++; if (index(substr($0,at+length(new)),old)) n++ }
        { print }
        END { if (n != 1) exit 1 }' "$tmp/$1" > "$tmp/next" || {
        echo "build.sh: $1 is not in the form that the audit knows: $2" >&2; exit 1; }
    mv "$tmp/next" "$tmp/$1"
}
cp "$root/toolchain/interp/int_state.mkt" "$root/toolchain/interp/int_exec.mkt" "$tmp/"
replace int_state.mkt '    pub live: bool,' '    pub live: bool, pub given: [u8; 4], pub supplied: usize, pub taken: usize, pub reads: u64,'
replace int_state.mkt ' live: false,' ' live: false, given: [0u8; 4], supplied: 0, taken: 0, reads: 0,'
cat >> "$tmp/int_state.mkt" <<'MAKOTO'

pub fn next_byte(x: &mut Exec) -> Option<u8> {
    x.reads += 1;
    if x.taken >= x.supplied { return None; }
    let byte = x.given[x.taken];
    x.taken += 1;
    Some(byte)
}
MAKOTO
replace int_exec.mkt 'if x.live {' 'if true {'
replace int_exec.mkt 'read_byte()' 'int_state::next_byte(&mut x)'
MAKOTO_SEED=$compiler sh "$root/formal/lean/audit/NativeProof/production/build.sh" "$here/main.mkt" "$out" \
    "int_state=$tmp/int_state" "int_exec=$tmp/int_exec"
