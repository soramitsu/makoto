#!/bin/sh
# Build the observers of the goal record from toolchain/obligations and the
# programs of formal/lean/audit/S1/observers.
#   build.sh COMPILER NEW_DIRECTORY [programs|changed]
# The directory gets `programs`, the generator of the obligations as it is, and
# `changed`, the same with the changes of goals.runs. It takes the label of the
# change that it makes:
#   programs FOLDER CASES [directed]
#   changed FOLDER CASES directed LABEL
set -eu
usage() { echo "usage: build.sh COMPILER NEW_DIRECTORY [programs|changed]" >&2; exit 2; }
[ "$#" = 2 ] || [ "$#" = 3 ] || usage
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../../.." && pwd -P)
s1=formal/lean/audit/S1/observers
case $1 in /*) compiler=$1 ;; *) compiler=$PWD/$1 ;; esac
case $2 in /*) out=$2 ;; *) out=$PWD/$2 ;; esac
case ${3:-programs} in programs|changed) ;; *) usage ;; esac
mkdir "$out"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/goal-changes.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

# The reader of the record measures the files of modules.txt.
MAKOTO_TOOL_SOURCES=$tmp/sources sh "$root/$s1/build.sh" "$compiler" "$tmp/none" programs
{ sed "s|^$root/||; s|\.mkt\$||" "$tmp/sources"; echo "$s1/programs.txt"; echo "$s1/build.sh"; echo toolchain/build-tool.sh; } |
    LC_ALL=C sort -u > "$tmp/list"
cmp "$tmp/list" "$here/modules.txt" >&2 || { echo "build.sh: modules.txt does not name the sources of the observer" >&2; exit 1; }
if [ "${3:-programs}" = programs ]; then sh "$root/$s1/build.sh" "$compiler" "$out/programs" programs; fi
if [ "${3:-changed}" = programs ]; then exit 0; fi

tree=$tmp/tree
sh "$root/$s1/freeze.sh" copy "$root" "$tree" toolchain/core toolchain/image toolchain/validate toolchain/interp \
    toolchain/obligations toolchain/nativeproof formal/search/observers
file=
# In the current file: replace the one place that has this text.
replace() { after '' "$1" "$2"; }
# The same for the first place after the one line that has another text.
after() {
    MARK=$1 OLD=$2 NEW=$3 awk '
        BEGIN { mark = ENVIRON["MARK"]; old = ENVIRON["OLD"]; new = ENVIRON["NEW"]; open = mark == "" }
        mark != "" && index($0,mark) { marks++; open = 1 }
        open && (mark == "" || !n) && (at = index($0,old)) {
            $0 = substr($0,1,at-1) new substr($0,at+length(old)); n++
            if (index(substr($0,at+length(new)),old)) n++
        }
        { print }
        END { if (n != 1 || (mark != "" && marks != 1)) exit 1 }' "$tree/$file" > "$tmp/next" || {
        echo "build.sh: $file is not in the form that the changes know: $2" >&2; exit 1; }
    cat "$tmp/next" > "$tree/$file"
}

# The number of a change is its line in goals.runs.
number=0
change() {
    number=$((number+1))
    [ "$(sed -n "${number}s/ .*//p" "$here/../goals.runs")" = "$1" ] || {
        echo "build.sh: line $number of goals.runs is not $1" >&2; exit 1; }
    label=$1 file=toolchain/obligations/$2.mkt
    on="w.change == $number" off="w.change != $number"
}
# Leave out one statement, or one after a line.
omit() { replace "$1" "if $off { $1 }"; }
omit_after() { after "$1" "$2" "if $off { $2 }"; }

file=toolchain/obligations/ob_world.mkt
replace '    pub projected: Vec<u64>,' '    pub projected: Vec<u64>, pub change: u64,'
after 'pub fn load(input: &[u8], rules: u64) -> Option<World> uses alloc {' 'projected: vec_new(),' 'projected: vec_new(), change: 0,'
after 'pub fn new_world(rules: u64) -> Option<World> uses alloc {' 'projected: vec_new(),' 'projected: vec_new(), change: 0,'

change NoOverflow ob_exec
omit_after 'let v = infix(arithmetic(op),a,b,&mut w.t);' 'raise(&mut w,&x,&st,key,OVERFLOW,span,what,claim);'
change LateCount ob_exec
replace 'let claim = lt(b,limit,&mut w.t);' "let mut claim = lt(b,limit,&mut w.t); if $on { claim = le(b,limit,&mut w.t); }"
change OpenEquation ob_exec
replace 'let term = imp(arms[k],same_value,&mut w.t);' "let mut term = imp(arms[k],same_value,&mut w.t); if $on { term = same_value; }"
change SwappedBranch ob_exec
replace 'if side == 1 { guard = t1(b"(= $0 false)",ct,&mut w.t);' \
    "if side == 1 { guard = t1(b\"(= \$0 false)\",ct,&mut w.t); if $on { guard = t1(b\"(= \$0 true)\",ct,&mut w.t); }"
change EqualMeasure ob_state
replace 'push(&mut parts,lt(now[j],before[j],&mut w.t));' \
    "if $on { push(&mut parts,ob_term::le(now[j],before[j],&mut w.t)); } else { push(&mut parts,lt(now[j],before[j],&mut w.t)); }"
change KeptLocal ob_exec
omit 'modified_set(&mut w,changed,body,FUEL);'
change NoEntry ob_exec
omit 'raise(&mut w,&x,&entry,key,INVARIANT_ENTRY,at,what,claim);'
change OpenExit ob_exec
replace 'let n = num((j+1) as u64,&mut w.t);' "let mut edge = (j+1) as u64; if $on { edge = j as u64; } let n = num(edge,&mut w.t);"
change LastIndex ob_exec
replace 'let claim = lt(idx,size,&mut w.t);' "let mut claim = lt(idx,size,&mut w.t); if $on { claim = le(idx,size,&mut w.t); }"
change NoVariant ob_exec
omit 'raise(&mut w,&x,&st,key,VARIANT_CLASS,span,what,claim);'
change OpenWildcard ob_exec
replace 'test = conj_keep(&parts,&mut w.t);' "test = conj_keep(&parts,&mut w.t); if $on { test = ob_term::yes(&mut w.t); }"
change FirstField ob_exec
replace 'let part = payload_of(&mut w,sty,sv,n,j as u64,span)?;' \
    "let mut field = j as u64; if $on { field = 0; } let part = payload_of(&mut w,sty,sv,n,field,span)?;"
change LostFields ob_place
replace 'let other = payload_of(&mut w,ty,root,pv,j as u64,span)?;' \
    "let mut field = j as u64; if $on { field = 0; } let other = payload_of(&mut w,ty,root,pv,field,span)?;"
change NoPrecondition ob_call
omit 'requirements(&mut w,&x,&st,&mut cenv,needs,key,if intrinsic != 0 { span } else { 0 },b"requires clause %d of `%q`",callee)?;'
change NoDescent ob_call
omit_after 'if x.this == THIS_FN && x.id == id && !open_ended {' 'descent(&mut w,&x,&mut st,&mut cenv,measure,key,span,callee)?;'
change LostSummary ob_call
after 'if kind == ob_host::CRYPTO_CLAUSE {' 'let prop = get(&w.p,item(&w.p,gives,j),CLAUSE_PROP);' \
    "if $on { continue; } let prop = get(&w.p,item(&w.p,gives,j),CLAUSE_PROP);"
change TrueLoan ob_place
after 'pub fn loan_read(' 'if r == 0 { return place(&mut w,&x,&st,pl,span); }' "if r == 0 {
        let mut whole = place(&mut w,&x,&st,pl,span)?;
        if $on && tag(&w.p,whole.b) == core_ids::TY_BOOL { whole.a = ob_term::leaf(ob_term::BTRUE,&mut w.t); }
        return Some(whole);
    }"
change LostFinal ob_call
omit 'wf_fact(&mut w,&mut st,ty,c.finals[j],origin,span)?;'
change LostRowLength ob_call
replace 'if bk == TY_ARRAY || bk == TY_SLICE {' "if bk == TY_ARRAY || (bk == TY_SLICE && $off) {"
change LostCutLength ob_exec
replace 'if tag(&w.p,ty) != TY_SLICE { continue; }' "if tag(&w.p,ty) != TY_SLICE || $on { continue; }"
change NarrowRow ob_render
replace 'let mut limit = num(65535,&mut w.t);' "let mut limit = num(65535,&mut w.t); if $on { limit = num(65536,&mut w.t); }"
change NarrowBytes ob_render
after 'let mut limit = num(65535,&mut w.t);' 'limit = num(67108864,&mut w.t);' "limit = num(67108864,&mut w.t); if $on { limit = num(65535,&mut w.t); }"
change NarrowWide ob_render
after 'let mut limit = num(65535,&mut w.t);' 'limit = max_term(INTTY_U64,&mut w);' "limit = max_term(INTTY_U64,&mut w); if $on { limit = num(4294967295,&mut w.t); }"
change LostLength ob_call
omit 'fact(&mut w,&mut st,kept,origin);'
change OldFinal ob_call
omit 'w.heap[after+l] = c.finals[j];'
change LostWriteBack ob_call
omit 'fact(&mut w,&mut st,t,written);'
change OtherOrder ob_call
after 'while r < roots.len() {' 'let mut why = 0u64;' "let mut q = r; if $on { q = roots.len()-ROOT-r; } let mut why = 0u64;"
replace 'if dst != 0 && roots[r] == dst-1 {' 'if dst != 0 && roots[q] == dst-1 {'
replace 'roots[r],why' 'roots[q],why'
replace 'roots[r+2] = d;' 'roots[q+2] = d;'
change LongArray ob_render
# Only the elements of the array itself get the longer range.
after 'let n = num(arrayty_1,&mut w.t);' 'let q = wf_elements(&mut w,el,e,n,depth,span,fuel-1)?;' \
    "if $on { w.change = 1000; } let q = wf_elements(&mut w,el,e,n,depth,span,fuel-1)?;"
after 'fn wf_elements(' 'if fuel == 0 { return None; }' "if fuel == 0 { return None; }
    let longer = w.change == 1000;
    if longer { w.change = $number; }"
after 'fn wf_elements(' 'let high = lt(i,size,&mut w.t);' 'let mut high = lt(i,size,&mut w.t); if longer { high = le(i,size,&mut w.t); }'
change LostAssertion ob_exec
omit 'raise_hint(&mut w,&x,&st,key,ASSERT,span,what,hint+1,claim);'
change NoFact ob_exec
omit_after 'origin = say1(&mut w,&x,b"s%d: assume (assumption ledger)",site);' 'fact(&mut w,&mut st,claim,origin);'
change LostRequires ob_wd
omit_after 'b"`%e` satisfies requires clause %d of `%q`"' 'raise(&mut w,&x,&st,key,SPEC_WF,span,what,claim);'
change LostResult ob_wd
after 'b"result of `%q`, under its domain"' 'wf_fact(&mut w,&mut st,ret,r,origin,span)' \
    "if $on { return Some(()); } wf_fact(&mut w,&mut st,ret,r,origin,span)"
change KeptFacts ob_wd
omit_after 'b"the left operand holds: `%e`"' 'restore(&mut st,m);'
change OpenArms ob_wd
omit_after 'b"`%e` matches the arm'"'"'s pattern"' 'fact(&mut w,&mut st,test,why);'
change LostPayload ob_wd
replace 'fact(&mut w,&mut st,t2_part,origin);' "if $off || !own { fact(&mut w,&mut st,t2_part,origin); }"
change OpenRange ob_wd
replace 'let claim = conj_keep(&parts,&mut w.t);' "let mut claim = conj_keep(&parts,&mut w.t); if $on { claim = parts[2]; }"
change FirstPayload ob_render
replace 'let part = payload_of(&mut w,sty,st,n,i as u64,span)?;' \
    "let mut field = i as u64; if $on { field = 0; } let part = payload_of(&mut w,sty,st,n,field,span)?;"
change TestedLast ob_render
replace '&& !wild && at+1 == len(&w.p,arms) {' "&& ((wild && $on) || (!wild && $off)) && at+1 == len(&w.p,arms) {"
[ "$(sed -n '$=' "$here/../goals.runs")" = "$number" ] || { echo "build.sh: goals.runs has other changes" >&2; exit 1; }

# The program takes the label, and the world gets the number.
file=$s1/s1_set.mkt
replace 'pub fn obligations(text: &[u8], rules: u64) -> Option<Set> uses alloc,io {' \
    'pub fn obligations(text: &[u8], rules: u64, change: u64) -> Option<Set> uses alloc,io {'
replace 'let w = ob_world::load(&text,rules)?;' 'let mut w = ob_world::load(&text,rules)?; w.change = change;'
{
    printf '\nconst LABELS: [u8; %s] = b"' "$(sed 's/ .*//' "$here/../goals.runs" | wc -c | tr -d ' ')"
    sed 's/ .*//' "$here/../goals.runs" | tr '\n' ' '
    cat <<'MAKOTO'
";
// The number of a change, which each guarded place compares.
pub fn change_number(label: &[u8]) -> Option<u64> {
    let mut at = 0usize;
    let mut n = 1u64;
    while at < LABELS.len() {
        let from = at;
        let mut same = true;
        while at < LABELS.len() && LABELS[at] != 32 {
            if at-from >= label.len() || LABELS[at] != label[at-from] { same = false; }
            at += 1;
        }
        if same && at-from == label.len() { return Some(n); }
        at += 1;
        n += 1;
    }
    None
}
MAKOTO
} >> "$tree/$file"
file=$s1/programs.mkt
replace '    packages: usize,' '    packages: usize, change: u64,'
replace 'let s = s1_set::obligations(&text,2)?;' 'let s = s1_set::obligations(&text,2,w.change)?;'
replace 'let s = s1_set::obligations(&c,2)?;' 'let s = s1_set::obligations(&c,2,w.change)?;'
replace 'let mut count = RANDOM;' 'let mut count = RANDOM; let mut change = 0u64;'
replace '|| os_arg(4,&mut one) != -2 {' '|| os_arg(5,&mut one) != -2 {'
replace '        count = 0;' '        let label = path_argument(4)?;
        match s1_set::change_number(&label) { Some(n) => { change = n; }, None => { return trouble(b"unknown change",&label); }, }
        count = 0;'
replace 'goals: 0, packages: 0 };' 'goals: 0, packages: 0, change: change };'
sh "$tree/$s1/build.sh" "$compiler" "$out/changed" programs
