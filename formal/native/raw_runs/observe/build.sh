#!/bin/sh
# Build the observer of the control positions and of the data runs.
#   build.sh COMPILER NEW_DIRECTORY
# NEW_DIRECTORY gets `runs`, and `previous`, the same program with the
# interpreter as it was before its repair: the drop of a field left the value
# in place there, so that a value dropped field by field was reported as not
# consumed.
set -eu
[ "$#" = 2 ] || { echo "usage: build.sh COMPILER NEW_DIRECTORY" >&2; exit 2; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../../.." && pwd -P)
case $1 in /*) compiler=$1 ;; *) compiler=$PWD/$1 ;; esac
mkdir "$2"
out=$(CDPATH='' cd "$2" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/raw-runs.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

# These copies of the interpreter keep four words for each word of compiled
# code that runs, as run_control.mkt describes, and change nothing else.
# `replace FILE OLD NEW` changes the one place that has this text.
replace() {
    awk -v old="$2" -v new="$3" '
        { at = index($0,old) }
        at { $0 = substr($0,1,at-1) new substr($0,at+length(old)); n++; if (index(substr($0,at+length(new)),old)) n++ }
        { print }
        END { if (n != 1) exit 1 }' "$tmp/$1" > "$tmp/next" || {
        echo "build.sh: $1 is not in the form that the observer knows: $2" >&2; exit 1; }
    mv "$tmp/next" "$tmp/$1"
}
cp "$root/toolchain/interp/int_state.mkt" "$root/toolchain/interp/int_exec.mkt" "$tmp/"
replace int_state.mkt '    pub live: bool,' '    pub live: bool, pub trail: Vec<u64>,'
replace int_state.mkt ' live: false,' ' live: false, trail: vec_new(),'
cat >> "$tmp/int_state.mkt" <<'MAKOTO'

pub fn keep_word(x: &mut Exec, task: u64) uses alloc {
    let place = x.pc as u64;
    let fid = x.fid;
    let depth = x.depth;
    let room = vec_try_reserve(&mut x.trail,4);
    assert room;
    vec_push(&mut x.trail,task);
    vec_push(&mut x.trail,fid);
    vec_push(&mut x.trail,depth);
    vec_push(&mut x.trail,place);
}
MAKOTO
replace int_exec.mkt '        let w = x.b.words[x.pc];' \
    '        let current = x.s.current; int_state::keep_word(&mut x,current); let w = x.b.words[x.pc];'
replace int_exec.mkt '        let how = run_frames(&mut x,&p);' \
    '        let how = run_frames(&mut x,&p); if how == LEAVES { int_state::keep_word(&mut x,18446744073709551615); }'
program() {
    MAKOTO_SEED=$compiler sh "$root/formal/lean/audit/NativeProof/production/build.sh" "$here/runs.mkt" "$out/$1" \
        "run_control=$here/run_control" "run_lab=$here/run_lab" "run_values=$here/run_values" "run_full=$here/run_full" \
        "run_static=$here/run_static" \
        "int_state=$tmp/int_state" "int_exec=$tmp/int_exec"
}
program runs
replace int_exec.mkt '    if fields { return int_state::write_place(' '    if false { return int_state::write_place('
program previous
