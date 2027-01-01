#!/bin/sh
# Build the observer of the interpreter and of the validator.
#   build.sh COMPILER NEW_DIRECTORY [runs|changed]
# NEW_DIRECTORY gets `runs`, and `changed`, the same program with one rule
# broken by --change LABEL. The third argument asks for one of them alone.
set -eu
usage() { echo "usage: build.sh COMPILER NEW_DIRECTORY [runs|changed]" >&2; exit 2; }
[ "$#" = 2 ] || [ "$#" = 3 ] || usage
case ${3:-} in ''|runs|changed) ;; *) usage ;; esac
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
    OLD=$2 NEW=$3 awk '
        BEGIN { old = ENVIRON["OLD"]; new = ENVIRON["NEW"] }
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

# modules.txt has every module of the observer, and after them the other files
# that it needs. The reader of the study measures the same files. A module with a copy in $tmp is taken from there.
program() {
    standard=$(sed -n 's|^std/||p' "$here/modules.txt")
    modules=$(sed -e '/^std\//d' -e '/[.]/d' "$here/modules.txt" | while read -r path; do
        if [ -f "$tmp/${path##*/}.mkt" ]; then echo "$tmp/${path##*/}"; else echo "$path"; fi
    done)
    # The module paths have no spaces.
    # shellcheck disable=SC2086
    (cd "$root" && sh toolchain/build-tool.sh "$compiler" "$here/runs.mkt" "$out/$1" --std "$standard" -- $modules)
}
[ "${3:-runs}" = changed ] || program runs
[ "${3:-changed}" = changed ] || exit 0

# Each change stands behind its number in changed/run_change.mkt.
cp "$root/toolchain/image/image.mkt" "$root/toolchain/interp/int_heap.mkt" "$root/toolchain/validate/val_flow.mkt" \
    "$root/toolchain/validate/val_body.mkt" "$here/changed/run_change.mkt" "$tmp/"
replace image.mkt '    pub root: u64,' '    pub root: u64, pub change: u64,'
replace image.mkt ' buckets: vec_new(), root: 0 };' ' buckets: vec_new(), root: 0, change: 0 };'
replace int_heap.mkt '    pub live: u64,' '    pub live: u64, pub change: u64,'
replace int_heap.mkt ' r: vec_new(), live: 0 };' ' r: vec_new(), live: 0, change: 0 };'
# RoundToZero: a right shift divides.
replace int_heap.mkt '    if a.t & 31 == INT { return integer(&mut h,ty,small(a) >> ' \
    '    if h.change == 1 && a.t & 31 == INT && k < 64 { let way = (1u128 << k) as i128; return integer(&mut h,ty,small(a)/way); }
    if a.t & 31 == INT { return integer(&mut h,ty,small(a) >> '
# LowestQuotient: the smallest integer can be divided by -1.
replace int_heap.mkt '        if is_signed(ty) && b.t & (31 | NEGATIVE) == INT | NEGATIVE && b.d == u64::MAX {' \
    '        if h.change != 2 && is_signed(ty) && b.t & (31 | NEGATIVE) == INT | NEGATIVE && b.d == u64::MAX {'
# ShiftBound: a right shift by the whole width is allowed.
replace int_heap.mkt '        if b.t & (31 | NEGATIVE) != INT || b.d >= bits_of(ty) as u64 { return fault(SHIFT); }' \
    '        let wide = h.change == 3 && op == 10 && b.t & (31 | NEGATIVE) == INT && b.d == bits_of(ty) as u64;
        if !wide && (b.t & (31 | NEGATIVE) != INT || b.d >= bits_of(ty) as u64) { return fault(SHIFT); }'
# WideCast: the bits of a signed integer of 128 bits are read as unsigned.
replace int_heap.mkt '    from_bits(&mut h,ty,z)' \
    '    if h.change == 4 && ty == 10 { return from_magnitude(&mut h,ty,false,z); }
    from_bits(&mut h,ty,z)'
replace int_heap.mkt '    from_bits(&mut h,ty,x ^ (0u128 -% 1u128))' \
    '    if h.change == 4 && ty == 10 { return from_magnitude(&mut h,ty,false,x ^ (0u128 -% 1u128)); }
    from_bits(&mut h,ty,x ^ (0u128 -% 1u128))'
# LastArm: the arms of a switch are tried from the last one.
replace int_exec.mkt '            while i < n && !switch_matches(&mut x,&p,get(&p,item(&p,arms,i),SWITCHARM_PATTERN),v) { i += 1; }' \
    '            let mut arm = 0usize;
            while i < n {
                arm = if p.change == 5 { n-1-i } else { i };
                if switch_matches(&mut x,&p,get(&p,item(&p,arms,arm),SWITCHARM_PATTERN),v) { break; }
                i += 1;
            }'
replace int_exec.mkt '            x.pc = x.b.words[x.pc+1+i] as usize;' '            x.pc = x.b.words[x.pc+1+arm] as usize;'
# ReversedPayload: a pattern binds the fields of a variant from the last one.
replace int_exec.mkt '            if b != 0 { let e = int_heap::copy_at(&mut x.h,v.d,i); int_state::store(&mut x,b-1,e); }' \
    '            let from = if p.change == 6 { n-1-i } else { i };
            if b != 0 { let e = int_heap::copy_at(&mut x.h,v.d,from); int_state::store(&mut x,b-1,e); }'
# SpelledPaths: only steps that are written alike may name the same place.
replace val_flow.mkt 'pub fn may_contain(p: &Image, a: Path, b: Path) -> bool {' \
    'pub fn may_contain(p: &Image, a: Path, b: Path) -> bool {
    if p.change == 7 { return is_prefix(&p,a,b); }'
# OneSide: a join forgets the holes of the other path.
replace val_flow.mkt '        if !whole(&s,q.local) || find_path(&p,&holes,q) < holes.n { continue; }' \
    '        if !whole(&s,q.local) || find_path(&p,&holes,q) < holes.n || p.change == 8 && !mine { continue; }'
# KeptFacts: a change of a place keeps the variants known of it.
replace val_flow.mkt '    retain(&p,&mut s.variants,CONTENT,q,keep,0);' \
    '    if p.change != 9 { retain(&p,&mut s.variants,CONTENT,q,keep,0); }'
# OpenReturn: a return may leave owners behind.
replace val_body.mkt '        if m > PARAMMODE_VALUE+1 || !maybe(&st,l) || ' '        if p.change == 10 || m > PARAMMODE_VALUE+1 || !maybe(&st,l) || '
# OnePass: the first state at the head of a loop counts as its fixpoint.
replace val_body.mkt '                stable = same_state(&p,&next,&st);' \
    '                stable = p.change == 11 || same_state(&p,&next,&st);'
replace val_body.mkt '                assign_state(&mut st,&next);' '                if p.change != 11 { assign_state(&mut st,&next); }'
# KeptField: the interpreter before its repair. The drop of a field left the
# value in place, so that a value dropped field by field was reported as not
# consumed.
replace int_exec.mkt '    if fields { return int_state::write_place(' '    if fields && p.change != 12 { return int_state::write_place('
program changed
