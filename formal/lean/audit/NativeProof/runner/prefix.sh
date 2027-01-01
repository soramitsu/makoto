#!/usr/bin/env bash
# Lift the choices of the branch expansion, and run it with changed copies.
# Every copy records why a case ended. An observed matrix is printed only
# after the expected reason has been seen.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
formal=$(CDPATH='' cd "$here/../.." && pwd -P)
root=$(CDPATH='' cd "$formal/../.." && pwd -P)
key=$1
shift
write=false
if [[ $key == prefix_source && ${1-} == --write ]]; then write=true; shift; fi
if (( $# )); then echo "usage: observer.sh $key [--write]" >&2; exit 2; fi
. "$here/runner/build.sh"
cd "$tmp"
work=$tmp
. "$here/production/tools.sh"
native=$root/toolchain/nativeproof
cp "$native/np_expand.mkt" "$native/np_prefix.mkt" "$native/np_rows.mkt" "$native/np_lower.mkt" .
prefix() { "$NATIVE_PROOF_AUDIT" prefix "$@"; }
prefix 0 0 > PrefixSource.lean
# changed FILE BEFORE AFTER: replace in place the only place of a text.
changed() {
    production_change "$1" "$2" "$3" > edited
    mv edited "$1"
}
# variant N: a module with the expansion, the reduction of a row and the
# projection of the columns. The fourth change has the wrong sign in the
# row of an impossible counterexample, the fifth reverses the columns.
variant() {
    local module=expand_$1.mkt
    cp np_expand.mkt "$module"
    cp np_rows.mkt rows
    cp np_lower.mkt lower
    case $1 in
        1) changed rows 'q = np_num::div(v,divisor as% i128).v;' 'q = v / (divisor as% i128);' ;;
        2) sed 's/np_prefix/changed_prefix/g' np_expand.mkt > "$module" ;;
        3) changed "$module" '                state = PREFIX;' '                state = DEAD;' ;;
        4) changed lower '        add_cell(&mut out,-1);' '        add_cell(&mut out,1);' ;;
        5) changed lower 'if s.columns[j] != 0 { push(&mut order,s.columns[j]); }' \
               'if s.columns[binders-1-j] != 0 { push(&mut order,s.columns[binders-1-j]); }' ;;
    esac
    changed "$module" 'join(c.tight[o+1],c.tight[o+2]) { return PREFIX; }' \
        'join(c.tight[o+1],c.tight[o+2]) { see_exit(0,&mut t); return PREFIX; }'
    changed "$module" 'if state == REFUSED { return false; }' 'if state == FIXED { see_exit(1,&mut t); } if state == REFUSED { return false; }'
    changed "$module" 'cuts.used += 1;' 'cuts.used += 1; see_exit(2,&mut t);'
    changed "$module" 'if probe.found {' 'if probe.found { see_exit(3,&mut t);'
    {
        awk '/^pub fn reduce\(/ { on = 1 } on { print } /^}/ { on = 0 }' rows |
            sed -e 's/^pub fn reduce(/fn see_reduce(/' -e 's/ magnitude(/ np_num::magnitude(/'
        echo 'fn see_project(s: &Columns, binders: usize, wide: &Branches, out: &mut Branches) -> bool uses alloc {'
        awk '/^    let mut order: Vec<u64> = vec_new\(\);$/ { on = 1 } on { print } /^}/ { on = 0 }' lower |
            sed 's/BRANCH\*/np_rows::BRANCH*/g'
        cat "$here/production/expansion.mkt.in"
    } >> "$module"
}
production_change np_prefix.mkt 'if round == largest {' 'if round == 0 {' > changed_prefix.mkt
if [[ $key == prefix_source ]]; then variants=(0 1 2 3); else variants=(0 4 5); fi
{
    echo 'fn run() -> Option<bool> uses alloc, io {'
    echo '    let mut t = ob_term::new_terms()?;'
    for i in "${variants[@]}"; do echo "    expand_$i::see_cases(&mut t);"; done
    echo '    Some(true)'
    echo '}'
    production_driver
} > driver.mkt
modules=()
if [[ $key == prefix_source ]]; then modules=(changed_prefix="$tmp/changed_prefix"); fi
for i in "${variants[@]}"; do variant "$i"; modules+=("expand_$i=$tmp/expand_$i"); done
MAKOTO_SEED=$(production_seed) sh "$here/production/build.sh" driver.mkt "$tmp/expansion" "${modules[@]}" >&2
./expansion > records
[[ $(wc -l < records) -eq $((9*${#variants[@]})) ]] || exit 1
if [[ $key == prefix_source ]]; then
    prefix 4 0 >> PrefixSource.lean
    if "$write"; then cp PrefixSource.lean "$here/PrefixSource.lean"
    else diff -u "$here/PrefixSource.lean" PrefixSource.lean; fi
    echo 'Matched arithmetic row rendering, four prefix exits, scheduling, gcd/projection cases and five altered controls.'
else
    prefix 5 0 > DirectControl.lean
    cd "$formal"
    export LEAN_PATH="$tmp:${LEAN_PATH:-$formal/.lake/build/lib/lean}"
    lean --root "$tmp" -DwarningAsError=true -o "$tmp/DirectControl.olean" "$tmp/DirectControl.lean"
    leanchecker DirectControl
    echo 'Checked the production fallback and signed column order. Reversing the fallback sign or column order and moving or truncating the multipliers failed the corresponding checks.'
fi
